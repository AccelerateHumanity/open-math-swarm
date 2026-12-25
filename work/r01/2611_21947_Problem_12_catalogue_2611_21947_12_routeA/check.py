# (1) random test of the construction in the proof (n=2,3,4); (2) pentagon example, n=4;
# (3) best value of the same bound over all vertex simplices of that example.
import numpy as np, itertools
from fractions import Fraction as Fr
from scipy.optimize import linprog
rng=np.random.default_rng(0)
worst={}
for n in (2,3,4):
    for _ in range(3000):
        N=n+1; Y=np.zeros((N,N)); m=rng.uniform(0,1,N)
        for k in range(N):
            o=[j for j in range(N) if j!=k]
            while 1:
                q=rng.dirichlet(np.ones(n)*rng.uniform(.1,2))*(1+m[k])
                if rng.random()<.5 and n>2: a,b=rng.choice(n,2,replace=False); t=rng.uniform(0,.5); q[a]+=t; q[b]-=t
                if abs(q).max()<=1: break
            Y[k,o]=q; Y[k,k]=-m[k]
        S=m.sum(); r=1/(n-S/2)
        for k in range(N):
            u=r*(1-m/2); u[k]-=r
            x=u-r/2*Y[k]                       # coefficients on the vertices of T
            assert x.min()>-1e-12 and abs(x.sum()+r/2-1)<1e-12
        worst[n]=max(worst.get(n,0),min(1+S,n/r))
print('construction ok; sampled maxima',worst,'bounds',{n:n*(2*n+1)/(n+2) for n in (2,3,4)})
N=5;n=4
Y=[[-1 if i==j else int((i-j)%5 in(1,4)) for j in range(5)] for i in range(5)]
def det(M):
    if not M: return 1
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
P=[[int(i==j) for j in range(5)] for i in range(5)]+Y
D={I:det([P[i] for i in I]) for I in itertools.combinations(range(10),5)}
print('pentagon: row sums',[sum(r) for r in Y],'max |det| over all 5 of the 10 points',max(map(abs,D.values())))
P=np.array(P,float)
def rho(Z):   # Z = all points in barycentric coordinates of the simplex
    M=len(Z); nv=N+1+N*M; A=[];b=[]
    A=[];
    for k in range(N):
        for j in range(N):
            r=np.zeros(nv); r[j]=1; r[N]=-(j==k); r[N+1+k*M:N+1+k*M+M]=-Z[:,j]; A.append(r)
    c=np.zeros(nv);c[N]=-1; B=np.zeros(len(A))
    for k in range(N):
        r=np.zeros(nv); r[N+1+k*M:N+1+k*M+M]=1; A.append(r)
    R=linprog(c,A_eq=np.array(A),b_eq=np.append(B,np.ones(N)),bounds=[(None,None)]*N+[(0,None)]*(1+N*M),method='highs')
    return R.x[N]
vals={}
for I,d in D.items():
    if d:
        Z=P@np.linalg.inv(P[list(I)]); S=np.maximum(-Z.min(0),0).sum(); a=1+S; b=np.maximum(Z.max(0),0).sum()-1; b/=rho(Z)
        vals[I]=(round(a,4),round(b,4),abs(d))
print('T itself: 1+S, n/rho =',vals[(0,1,2,3,4)]); print('best over vertex simplices',min(vals.items(),key=lambda t:min(t[1][:2])))
