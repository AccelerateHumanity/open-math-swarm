import numpy as np, sys, random, time, itertools
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
from collections import Counter
# shape: heights r[0..p-1], widths w[0..p-1]; block (i,j) present iff i+j<=p-1
def cds(r,w):
    p=len(r); R=[0]; W=[0]
    for x in r: R.append(R[-1]+x)
    for x in w: W.append(W[-1]+x)
    U=lambda a,b: sum(r[i]*w[j] for i in range(a,p) for j in range(b,p-i))
    c=sorted({(R[a]+W[b],U(a,b)) for a in range(p+1) for b in range(p+1)})
    n=max(W[p],R[p]); S=[min(k*d+u for d,u in c) for k in range(n+1)]
    return [S[k+1]-S[k] for k in range(n)]
def clusters(d):
    out=[];cur=[]
    for x in d:
        if cur and cur[0]-x>1: out.append(cur);cur=[]
        cur.append(x)
    out.append(cur); return [(len(c),sum(c)) for c in out]
def system(r,w,cl):
    p=len(r); cells=[(i,j) for i in range(p) for j in range(p-i)]; G=len(cl); N=len(cells)
    v=lambda g,k:g*N+k
    Er=[];Ec=[];be=[];Ur=[];Uc=[];bu=[]
    for k,(i,j) in enumerate(cells):
        for g in range(G): Er.append(len(be));Ec.append(v(g,k))
        be.append(r[i]*w[j])
    for g,(n,s) in enumerate(cl):
        for k in range(N): Er.append(len(be));Ec.append(v(g,k))
        be.append(s)
        for i in range(p):
            for k,(a,b) in enumerate(cells):
                if a==i: Ur.append(len(bu));Uc.append(v(g,k))
            bu.append(n*r[i])
            for k,(a,b) in enumerate(cells):
                if b==i: Ur.append(len(bu));Uc.append(v(g,k))
            bu.append(n*w[i])
    A=coo_matrix((np.ones(len(Er)),(Er,Ec)),shape=(len(be),G*N)).tocsr()
    B=coo_matrix((np.ones(len(Ur)),(Ur,Uc)),shape=(len(bu),G*N)).tocsr()
    return A,np.array(be),B,np.array(bu)
def test(r,w):
    d=cds(r,w); cl=clusters(d)
    if len(cl)<=2: return len(cl),'thm'
    A,be,B,bu=system(r,w,cl); n=A.shape[1]
    res=milp(np.zeros(n),constraints=[LinearConstraint(A,be,be),LinearConstraint(B,-np.inf,bu)],integrality=np.ones(n),bounds=Bounds(0,np.inf),options=dict(time_limit=60))
    if res.status==0:
        x=np.rint(res.x).astype(int)
        if (x>=0).all() and (A.astype(int)@x==be).all() and (B.astype(int)@x<=bu).all(): return len(cl),'ok'
    from cpcheck import cps
    st,Y=cps(r,w,cl)
    if Y is not None:
        for v in Y.values(): assert v>=0
        return len(cl),'ok(highs false)'
    lp=linprog(np.zeros(n),A_ub=B,b_ub=bu,A_eq=A,b_eq=be)
    return len(cl),'BAD cp=%s milp=%s lp=%s'%(st,res.status,lp.status)
if __name__=='__main__':
    C=Counter()
    if sys.argv[1]=='ex':
        p,M=map(int,sys.argv[2:4]); k,K=map(int,sys.argv[4:6])
        for n,x in enumerate(itertools.product(range(1,M+1),repeat=2*p)):
            if n%K!=k or x[:p]<x[p:]: continue
            g,s=test(x[:p],x[p:]);C[(p,g,s[:3])]+=1
            if s[:3]=='BAD': print(x,g,s,flush=True)
    else:
        seed=int(sys.argv[1]);p0,p1,M,T=map(int,sys.argv[2:6]); random.seed(seed);t=time.time()
        while time.time()-t<T:
            p=random.randint(p0,p1);m=random.choice([2,3,5,M,M])
            r=[random.randint(1,random.choice([1,m,m])) for _ in range(p)];w=[random.randint(1,random.choice([1,m,m])) for _ in range(p)]
            g,s=test(r,w);C[(p,g,s[:3])]+=1
            if s[:3]=='BAD': print(r,w,g,s,cds(r,w),flush=True)
    print('DONE',sorted(C.items()))
