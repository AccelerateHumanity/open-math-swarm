import numpy as np
from math import sqrt
from scipy.optimize import linprog
def lap(n,E,w):
    L=np.zeros((n,n))
    for (i,j),c in zip(E,w): L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
    return L
def F(n,E,w):
    l=np.linalg.eigvalsh(lap(n,E,w)); return l[1]*np.sum(1/l[1:])
rng=np.random.default_rng(0)
print("paths: explicit optimum value, formula, best of random/perturbed weights")
for n in range(3,13):
    g=[sqrt(j*(n-j)) for j in range(n+1)]
    c=np.array([g[j]/(2*g[j]-g[j-1]-g[j+1]) for j in range(1,n)]); E=[(i,i+1) for i in range(n-1)]
    val=sum((g[j]-g[j-1])**2 for j in range(1,n+1))/n
    b=max(F(n,E,c*np.exp(s*rng.normal(size=n-1))) for s in (.01,.1,.5,2) for _ in range(2000))
    print(n,F(n,E,c),val,b)
print("K_{2,m}: uniform, broken, m+1/m")
for m in range(2,9):
    E=[(a,2+i) for a in (0,1) for i in range(m)]
    s=(m-sqrt(m*m-4))/2   # s/(1+s)^2=1/(m+2)
    print(m,F(m+2,E,[1]*2*m),F(m+2,E,[s]*m+[1]*m),m+1/m)
E=[(a,2+i) for a in (0,1) for i in range(3)]
print("weights 5,12:",np.linalg.eigvalsh(lap(5,E,[5]*3+[12]*3)),F(5,E,[5]*3+[12]*3),2+17/18+17/50)
b=max(F(5,E,np.exp(s*rng.normal(size=6))) for s in (.3,1,2,4) for _ in range(20000)); print("random max K23",b)
# relaxation for C4+pendant. vertices v,a,1,2,b ; averaged (1<->2) resistances; variables P,rab,r12,x=r_a1,y=r_b1,t
# minimise t=lambda_max bound with trace L^+ =1 by cutting planes
def rmat(z):
    P,ab,q,x,y=z; r=np.zeros((5,5))
    def s(i,j,c): r[i,j]=r[j,i]=c
    s(0,1,P);s(0,2,P+x);s(0,3,P+x);s(0,4,P+ab);s(1,2,x);s(1,3,x);s(1,4,ab);s(2,3,q);s(2,4,y);s(3,4,y); return r
J=np.eye(5)-1/5
B=[-.5*J@rmat(e)@J for e in np.eye(5)]
A=[];bb=[]
tri=[[0,1,0,-1,-1],[0,0,1,-2,0],[0,0,1,0,-2],[0,-1,0,1,-1],[0,-1,0,-1,1],   # triangle
     [0,1,1,-2,-2],[0,-2,-2,2,2]]  # rab+r12<=Q<=2(rab+r12), Q=2x+2y
for c in tri: A.append(c+[0]);bb.append(0)
for it in range(400):
    r=linprog([0]*5+[1],A_ub=A,b_ub=bb,A_eq=[[np.trace(M) for M in B]+[0]],b_eq=[1],bounds=[(0,None)]*5+[(-9,None)])
    M=sum(z*Bm for z,Bm in zip(r.x,B)); l,U=np.linalg.eigh(M)
    if it<8 or l[-1]-r.x[5]<1e-9: print(it,'lower bound on 1/F',r.x[5],'F<=',1/r.x[5],r.x)
    if l[-1]-r.x[5]<1e-9: break
    for k in range(5):
        if l[k]>r.x[5]: u=U[:,k]; A.append([u@Bm@u for Bm in B]+[-1]);bb.append(0)
