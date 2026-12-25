# Level "1.5" SDP (Schrijver triple type) symmetrised under Sp(2m,2) for max M|A|-2e(A), 0 in A
import numpy as np, cvxpy as cp, sys
m=int(sys.argv[1]); loc=int(sys.argv[2]); M=2**m; N=M*M
def om(x,y): return bin(((x>>m)&y)^((y>>m)&x)&(M-1)).count('1')&1
O=np.array([[om(x,y) for y in range(N)] for x in range(N)])
# vars: 0:const 1:p1 2:pc 3:pn 4:d0 (dep comm) 5:d1 6..9:t0..t3
def lab(*s):
    s=set(s)-{0}
    if not s: return 0
    if len(s)==1: return 1
    s=list(s)
    if len(s)==2: return 2+O[s[0],s[1]]
    x,y,z=s
    if x^y^z==0: return 4+O[x,y]
    return 6+O[x,y]+O[y,z]+O[x,z]
z=1
L1=np.array([[lab(x,y) for y in range(N)] for x in range(N)])
L2=np.array([[lab(x,y,z) for y in range(N)] for x in range(N)])
# block diagonalise with commutant of Stab(z)
rng=np.random.default_rng(0)
# orbitals of stabiliser: refine labels
key=lambda x,y:(L1[x,y],L2[x,y],lab(x),lab(y),lab(x,z),lab(y,z),int(x==y),int(x^y==z),int(x==0),int(y==0),int(x==z),int(y==z))
R=np.empty((N,N));tab={}
for x in range(N):
    for y in range(N):
        k=min(key(x,y),key(y,x)); 
        if k not in tab: tab[k]=rng.normal()
        R[x,y]=tab[k]
w,U=np.linalg.eigh(R)
R2=np.empty((N,N));tab={}
for x in range(N):
    for y in range(N):
        k=min(key(x,y),key(y,x)); 
        if k not in tab: tab[k]=rng.normal()
        R2[x,y]=tab[k]
reps=[];i=0
while i<N:
    j=i
    while j+1<N and w[j+1]-w[j]<1e-7: j+=1
    reps.append(U[:,i:j+1]); i=j+1
# group eigenspaces that are linked by R2; choose aligned vectors
blocks=[];used=[0]*len(reps)
for a in range(len(reps)):
    if used[a]: continue
    v=reps[a][:,0]; vs=[v]; used[a]=1
    for b in range(a+1,len(reps)):
        if used[b] or reps[b].shape[1]!=reps[a].shape[1]: continue
        pr=reps[b]@(reps[b].T@(R2@v))
        if np.linalg.norm(pr)>1e-7: vs.append(pr/np.linalg.norm(pr)); used[b]=1
    blocks.append(np.array(vs).T)
print("blocks",[b.shape[1] for b in blocks],"mult",sum(b.shape[1] for b in blocks))
p=cp.Variable(10)
cons=[p[0]==1,p>=0,p<=1]
E1=[(L1==i).astype(float) for i in range(10)];E2=[(L2==i).astype(float) for i in range(10)]
def psd(E):
    for B in blocks:
        cs=[B.T@e@B for e in E]
        k=B.shape[1]
        ex=sum(p[i]*((cs[i]+cs[i].T)/2) for i in range(10) if np.abs(cs[i]).max()>1e-12)
        cons.append(ex>>0 if k>1 else ex[0,0]>=0)
psd(E2); psd([a-b for a,b in zip(E1,E2)])
def deg_with(S,sgn):  # E prod_S f * deg(x) , x=S[0] as vec
    c=np.zeros(10)
    for v in range(N):
        if O[S[0],v]: c[lab(*S,v)]+=1
    return c
if loc:
    xs=[(1,0),(1,2),(1,M)] if m>1 else [(1,0),(1,M)]
    for (x,y) in xs:
        cA=deg_with((x,y),1); l=lab(x,y)
        cons.append(cA@p<=M/2*p[l])
        # x notin A , y in A : sum over v~x E f(y) f(v)(1-f(x)) >= M/2 (E f(y)-E f(x)f(y))
        c=np.zeros(10)
        for v in range(N):
            if O[x,v]: c[lab(y,v)]+=1
        cons.append((c-cA)@p>=M/2*(p[lab(y)]-p[l]))
        # x in A, y notin A
        c=np.zeros(10)
        for v in range(N):
            if O[x,v]: c[lab(x,v)]+=1
        cons.append((c-cA)@p<=M/2*(p[lab(x)]-p[l]))
obj=M*(1+(N-1)*p[1])-(N-1)*N/2*p[3]
pr=cp.Problem(cp.Maximize(obj/N),cons)
pr.solve(solver=cp.CLARABEL)
print(m,loc,pr.status,"opt/M^2 =",pr.value); print(p.value, "size/M",(1+(N-1)*p.value[1])/M)
