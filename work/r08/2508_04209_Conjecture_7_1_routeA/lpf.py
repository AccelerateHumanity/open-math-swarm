import numpy as np, scipy.sparse as sp, sys
from scipy.optimize import linprog
N=int(sys.argv[1]);mode=sys.argv[2] if len(sys.argv)>2 else ''
V=[(a/N,b/N) for a in range(N+1) for b in range(N+1-a)];nv=len(V);f=np.array([v[0] for v in V]);t=np.array([v[1] for v in V])
g=np.linspace(-1,1,int(sys.argv[4]) if len(sys.argv)>4 else 11)
rows=[]
for i in range(nv):
  for j in range(i+1):
    for u in g:
      for w in g:
        fq=u*np.sqrt(f[i]*f[j]);tq=w*np.sqrt(t[i]*t[j])
        lim=np.sqrt(max(0,(1-f[i]-t[i])*(1-f[j]-t[j])))
        if abs(fq+tq)>lim+1e-9:
            # move to boundary by adjusting fq then clip
            fq2=np.sign(fq+tq)*lim-tq
            if abs(fq2)>np.sqrt(f[i]*f[j])+1e-12: continue
            fq=fq2
        rows.append((i,j,fq,tq))
R=np.array(rows);i=R[:,0].astype(int);j=R[:,1].astype(int);fq=R[:,2];tq=R[:,3];P=fq+tq;p=f+t
R0=np.unique(np.round(R,10),axis=0);i=R0[:,0].astype(int);j=R0[:,1].astype(int);fq=R0[:,2];tq=R0[:,3];P=fq+tq
n=len(i);F0=np.maximum(p[i]+p[j]-2*P-1-(t[i]+t[j])/2,0);mi=np.minimum(p[j]-P,1-p[i]+P);mj=np.minimum(p[i]-P,1-p[j]+P)
# vars: x,a,b,A,B,C,E,H (nv each), s
def vert(k,ci,cj):
    return sp.csr_matrix((np.r_[ci,cj],(np.r_[np.arange(n),np.arange(n)],np.r_[i,j])),shape=(n,nv))
# F0 + y*mi - G <= s ; F0 - y*mj - G <= s, y=x_i-x_j
G=[vert(0,fq,fq),vert(0,tq,tq),vert(0,fq**2,fq**2),vert(0,fq*tq,fq*tq),vert(0,tq**2,tq**2),vert(0,f[j],f[i]),vert(0,t[j],t[i])]
one=sp.csr_matrix(np.ones((n,1)))
A1=sp.hstack([vert(0,mi,-mi)]+[-q for q in G]+[-one]);A2=sp.hstack([vert(0,-mj,mj)]+[-q for q in G]+[-one])
d=lambda v:sp.diags(v);z=sp.csr_matrix((nv,nv))
bud=sp.hstack([z,d(-f),d(-t),d(f*(1-f)),d(-f*t),d(t*(1-t)),d(-f),d(-t),sp.csr_matrix((nv,1))])
# r^2/2,rm/2: E<=p/2 , H<=0 : (r sum E + m sum H <= r(r+m)/2); trade: E=p/2-c.. ignore
A=sp.vstack([A1,A2,bud]).tocsr();b=np.r_[-F0,-F0,(f+t)/2]
bd=[(-20,20)]*(6*nv)+[(-20,q/2) for q in p]+[(-20,0)]*nv+[(None,None)]
if mode=='nox':bd[:nv]=[(0,0)]*nv
c=np.zeros(8*nv+1);c[-1]=1
r=linprog(c,A_ub=A,b_ub=b,bounds=bd,method='highs-ipm')
print(N,n,r.status,'violation',r.fun)
X=r.x[:-1].reshape(8,nv)
lam=-r.ineqlin.marginals;o=np.argsort(-(lam[:n]+lam[n:2*n]))[:15]
for q in o:print(round(lam[q]+lam[n+q],4),(f[i[q]],t[i[q]]),(f[j[q]],t[j[q]]),round(fq[q],3),round(tq[q],3))
np.set_printoptions(precision=3,suppress=True,linewidth=200)
if len(sys.argv)>3:
  for q in range(nv):print(V[q],X[:,q])
