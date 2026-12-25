import sys; from fractions import Fraction as Fr
from small5 import *
names=['s0triv','s1std','s0std']; C=Fr(sys.argv[1]); DEN=int(sys.argv[2])
B=[[moments(F[n][1],m,F[n][0]) for m in R] for n in names]; ks=[b[0].shape[0] for b in B]
d=np.array([1-bin(m).count('1')/10 for m in R]); nv=1+sum(k*(k+1)//2 for k in ks); rows=[];r2=2**.5
# d-C-<Q,M> >= t*0.0?, Q-tI psd, max t
rows=[];bb=[]
for h in range(len(R)):
    r=[1.]
    for b,k in zip(B,ks):
        for j in range(k):
            for i in range(j+1): r.append(b[h][i,j]*(1 if i==j else r2))
    rows.append(r);bb.append(d[h]-float(C))
o=1
for k in ks:
    for j in range(k):
        for i in range(j+1):
            r=[0.]*nv;r[o]=-1.;r[0]=1. if i==j else 0.;rows.append(r);bb.append(0.);o+=1
c=np.zeros(nv);c[0]=-1;st=clarabel.DefaultSettings();st.verbose=False
s=clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),c,sp.csc_matrix(np.array(rows)),np.array(bb),[clarabel.NonnegativeConeT(len(R))]+[clarabel.PSDTriangleConeT(k) for k in ks],st).solve()
x=np.array(s.x);print('t',x[0]);o=1;Qs=[]
for n,k in zip(names,ks):
    Q=[[Fr(0)]*k for _ in range(k)]
    for j in range(k):
        for i in range(j+1): Q[i][j]=Q[j][i]=Fr(round(x[o]*(1 if i==j else 1/r2)*DEN),DEN);o+=1
    Qs.append(Q);print(n,[[str(a) for a in r] for r in Q])
# exact check
def exact(m,n,Q):
    e=lambda *t:(m>>ix[tuple(sorted(t))])&1
    v=Fr(0)
    for p in perms:
        x,y,z,w,u=p; s=e(x,y,z);a=F[n][1](s,e(x,y,w),e(x,z,w),e(y,z,w));b=F[n][1](s,e(x,y,u),e(x,z,u),e(y,z,u))
        v+=sum(Q[i][j]*a[i]*b[j] for i in range(len(a)) for j in range(len(a)))
    return v/120
sl=[Fr(10-bin(m).count('1'),10)-C-sum(exact(m,n,Q) for n,Q in zip(names,Qs)) for m in R]
print('min slack',float(min(sl)),min(sl)>=0)
for Q in Qs:
    k=len(Q);A=[r[:] for r in Q]
    for i in range(k):
        print('pivot',A[i][i],float(A[i][i]),[str(A[i][j]/A[i][i]) for j in range(i+1,k)])
        for a in range(i+1,k):
            l=A[a][i]/A[i][i]
            for b in range(k): A[a][b]-=l*A[i][b]
