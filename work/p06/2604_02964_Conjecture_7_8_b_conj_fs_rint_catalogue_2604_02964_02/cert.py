import numpy as np
from fractions import Fraction as F
S="s0 s1 vm vp d2 d1 d0 e2 e0".split(); ix={s:i for i,s in enumerate(S)}
T={"s0":[("s0",1),("d2",0),("s1",0),("vm",-1)],"s1":[("s0",1),("d0",1),("s1",0),("vp",0)],
"vm":[("d1",1),("vm",0)],"vp":[("d0",1),("vp",0)],"d2":[("d2",0),("s1",0),("e2",0),("vm",-1)],
"d1":[("d2",0),("s1",0),("e0",0),("vm",-1)],"d0":[("s0",1),("d0",1),("d2",0),("s1",0),("e0",0),("vm",-1)],
"e2":[("d0",1),("s1",0),("e2",0),("vp",0)],"e0":[("s0",1),("d0",1),("d0",1),("s1",0),("e0",0),("vp",0)]}
M=[[0]*9 for _ in S]; W=[[0]*9 for _ in S]
for s in S:
    for t,d in T[s]: M[ix[t]][ix[s]]+=1; W[ix[t]][ix[s]]+=d
a=[1]+[0]*8; r=[1]+[0]*8; acc=[0,1,6,8]
for n in range(1,19):
    if n<13: print(n,sum(a[i] for i in acc),sum(r[i] for i in acc))
    r=[sum(M[i][j]*r[j]+W[i][j]*a[j] for j in range(9)) for i in range(9)]
    a=[sum(M[i][j]*a[j] for j in range(9)) for i in range(9)]
Mn=np.array(M,float);Wn=np.array(W,float)
ev,V=np.linalg.eig(Mn); k=np.argmax(ev.real); lam=ev[k].real; v=V[:,k].real; v/=v.sum(); print(sorted(ev,key=abs)[::-1],v)
l,U=np.linalg.eig(Mn.T); u=U[:,np.argmax(l.real)].real
rho=u@Wn@v/(u@Mn@v); print("rho",rho, rho-.375)
# flux: sum_s M(t,s)(alpha+k_t-k_s)a_s - W a =0 ; want = eps_t*v_t positive
alpha=float(F(3,8)-F(1,20000)); print("alpha",alpha)
A=np.zeros((9,9))
for t in range(9):
    for s in range(9):
        A[t,t]+=Mn[t,s]*v[s]; A[t,s]-=Mn[t,s]*v[s]
b=-(alpha*Mn@v-Wn@v)
# choose eps const relative
eps=(u@(-b))/(u@(Mn@v)); b2=b+eps*(Mn@v)
kap=np.linalg.lstsq(A,b2,rcond=None)[0]; kap-=kap[0]; print("eps",eps,"kap",kap,"res",A@kap-b2)
for den in (20000,40000,100000,200000,1000000):
    K=[round(x*den) for x in kap]; al=round(alpha*den)
    Fm=[[M[t][s]*(al+K[t]-K[s])-den*W[t][s] for s in range(9)] for t in range(9)]
    MJ=[[int(i==j) for j in range(9)] for i in range(9)]
    for J in range(0,40):
        if all(sum(Fm[t][s]*MJ[s][j] for s in range(9))>=0 for t in range(9) for j in range(9)): print(den,"J",J,al,K);break
        MJ=[[sum(M[i][k]*MJ[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
