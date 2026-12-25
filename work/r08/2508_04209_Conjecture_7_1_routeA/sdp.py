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


import cvxpy as cp
mode=sys.argv[2]
z=cp.Variable(8*nv+1);cons=[];
KE=sp.csr_matrix((np.ones(n),(np.arange(n),i*nv+j)),shape=(n,nv*nv))
extra=0;cost=0
Ks={}
def add(nm,coef,diagcost):
    global extra,cost
    K=cp.Variable((nv,nv),PSD=True);Ks[nm]=K
    kv=KE@cp.vec(K,order='C');extra=extra+cp.multiply(coef,kv);cost=cost+cp.multiply(diagcost/2,cp.diag(K))
if 't' in mode: add('T-',-tq,t)
if 'f' in mode: add('F-',-fq,f)
if 'T' in mode: add('T+',tq,1-t)
if 'F' in mode: add('F+',fq,1-f)
if 'P' in mode: add('P+',P,1-p)
if 'c' in mode: add('c',-np.ones(n),np.ones(nv))
if 'q' in mode: add('tt',-tq*tq,t*t);add('ff',-fq*fq,f*f);add('ft',-fq*tq,f*t)
Ds=sp.csr_matrix((np.r_[np.ones(n),-np.ones(n)],(np.r_[np.arange(n),np.arange(n)],np.r_[i,j])),shape=(n,nv))
xs={}
if 'r' in mode:
  for (ss,tt) in [(1,.5),(1,0),(0,1),(.5,1),(.5,.5)]:
    xx=cp.Variable(nv);uu=cp.Variable(n);xs[ss,tt]=xx
    M_=ss*(f[i]+f[j]-2*fq)+tt*(t[i]+t[j]-2*tq)-1;d_=ss*f+tt*t
    cons+=[uu>=Ds@xx,uu>=-(Ds@xx),xx<=5,xx>=-5]
    # enters LHS: subtract from extra
    extra=extra-cp.multiply(.5*(1-abs(M_)),uu)+cp.multiply(.5*(d_[i]-d_[j]),Ds@xx)
nc=len(cons)
kk=z[-1]
Gz=A[:2*n]@z
cons+=[A[:n]@z-extra<=b[:n],A[n:2*n]@z-extra<=b[n:2*n],bud@z+cost<=b[2*n:]]
lo=np.array([q[0] if q[0] is not None else -50 for q in bd],float);hi=np.array([q[1] if q[1] is not None else 50 for q in bd],float)
if 'x' not in mode: lo[:nv]=0;hi[:nv]=0
cons+=[z>=lo,z<=hi]
pr=cp.Problem(cp.Minimize(kk),cons);pr.solve(solver=cp.CLARABEL,max_iter=100)
lam=cons[nc].dual_value+cons[nc+1].dual_value;o=np.argsort(-lam)[:14]
if 'v' in mode or 'd' in mode:
  for q in o:print(round(lam[q],4),V[i[q]],V[j[q]],round(fq[q],3),round(tq[q],3),round(F0[q],3))
print(N,n,mode,pr.status,'violation',pr.value,flush=True)
np.set_printoptions(precision=3,suppress=True,linewidth=200)
if 'v' in mode:
    X=z.value[:-1].reshape(8,nv)
    for q in range(nv):print(V[q],X[:,q])
    for q_ in xs:print(q_,xs[q_].value)
    for nm,K in Ks.items():
        w,U=np.linalg.eigh(K.value);print(nm,w[-4:]);print(np.c_[f,t,U[:,-3:]*np.sqrt(np.maximum(w[-3:],0))])
