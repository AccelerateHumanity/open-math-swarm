# functional LP: types (phi,theta) on a grid; unknown per type: u,v,w,f,g,x^tau. Pointwise certificate
#  E*(a-1-thb) + sum_tau |dx|c_tau - dx*d_tau  <= 1/2(p_i phi_j+p_j phi_i)+ sym[u q^2+v r^2+w r q+f q+g r] + eps
#  with u(th-th^2)+v(ph-ph^2)-w ph th-f th-g ph = p/2+p ph/2  (row identities)
import numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
M=int(sys.argv[1]);TS=eval(sys.argv[2]);NG=int(sys.argv[3]) if len(sys.argv)>3 else 11
ty=[(i/M,j/M) for i in range(M+1) for j in range(M+1-i) if i+j>0]
nt=len(ty);q0=5+len(TS);NV=nt*q0+1
B=float(sys.argv[4]) if len(sys.argv)>4 else 200.
def rows():
    for a in range(nt):
        for b in range(a+1):
            f1,t1=ty[a];f2,t2=ty[b];p1=f1+t1;p2=f2+t2
            rm=np.sqrt(f1*f2);qm=np.sqrt(t1*t2)
            r,q=np.meshgrid(np.linspace(-rm,rm,NG) if rm>0 else [0.],np.linspace(-qm,qm,NG) if qm>0 else [0.])
            r=r.ravel();q=q.ravel();l=np.sqrt((1-p1)*(1-p2))
            # add boundary points
            if rm>0 and qm>0:
                rr=np.linspace(-rm,rm,2*NG);r=np.r_[r,rr,rr];q=np.r_[q,l-rr,-l-rr]
            else:
                r=np.r_[r,np.clip([l,-l],-rm,rm)];q=np.r_[q,np.clip([l,-l],-qm,qm)]
            ok=(abs(r)<=rm+1e-12)&(abs(q)<=qm+1e-12)&(abs(r+q)<=l+1e-9);r=r[ok];q=q[ok]
            yield a,b,r,q
data=[];ia=[];ja=[];rhs=[];m=0
for a,b,r,q in rows():
    f1,t1=ty[a];f2,t2=ty[b];p1=f1+t1;p2=f2+t2;K=len(r)
    al=p1+p2-2*r-2*q;C0=(p1*f2+p2*f1)/2
    for E in (0,1):
        for sg in np.ndindex(*([2]*len(TS))):
            co=[q*q,r*r,r*q,q,r]
            blocks=[]
            for c,cc in enumerate(co):
                blocks+= [(a*q0+c,-cc),(b*q0+c,-cc)]
            for e,t in enumerate(TS):
                at=f1+f2-2*r+t/2*(t1+t2-2*q);d=f1-f2+t/2*(t1-t2);s=1-2*sg[e]
                ct=(at if E==0 else 2-at)
                cf=s*ct-d
                blocks+=[(a*q0+5+e,cf),(b*q0+5+e,-cf)]
            blocks.append((NV-1,-np.ones(K)))
            for col,v in blocks:
                ia.append(np.arange(m,m+K));ja.append(np.full(K,col));data.append(v)
            rhs.append(C0-E*(al-1-(t1+t2)/2)*np.ones(K));m+=K
A=csr_matrix((np.concatenate(data),(np.concatenate(ia),np.concatenate(ja))),shape=(m,NV));b=np.concatenate(rhs)
Aeq=np.zeros((nt,NV));beq=np.zeros(nt)
for a,(f,t) in enumerate(ty):
    Aeq[a,a*q0:a*q0+5]=[t-t*t,f-f*f,-f*t,-t,-f];beq[a]=(f+t)*(1+f)/2
bd=[(-B,B)]*(NV-1)+[(0,None)]
c=np.zeros(NV);c[-1]=1
rng=np.random.default_rng(0);act=rng.random(m)<min(1,20000/m)
for it in range(40):
    res=linprog(c,A_ub=A[act],b_ub=b[act],A_eq=csr_matrix(Aeq),b_eq=beq,bounds=bd,method='highs')
    if res.status!=0:print(res.message);break
    vio=A@res.x-b
    print(it,m,act.sum(),"eps",res.x[-1],"maxvio",vio.max(),flush=True)
    if vio.max()<1e-7:break
    idx=np.where(vio>1e-7)[0];act[idx[np.argsort(-vio[idx])[:15000]]]=True
sol=res.x[:-1].reshape(nt,q0);np.save(f'/root/lab/tmp/b/sol.npy',sol)
print(" phi theta | u v w f g x");
for a,(f,t) in enumerate(ty):print(round(f,3),round(t,3),np.round(sol[a],3))
