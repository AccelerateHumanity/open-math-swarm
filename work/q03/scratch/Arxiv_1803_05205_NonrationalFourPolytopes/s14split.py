# general slot search with forced doubling (hull vertices), optimising slot angles
import numpy as np, itertools as I, sys, pickle, time
from multiprocessing import Pool
from scipy.optimize import linprog, minimize
import scipy.sparse as sp
r5=5**.5
exec(open('search3.py').read().split("def run(")[0])
def charts(t):
    P=config(t);N=list(P);Q=np.array([P[n] for n in N],float);lines=set()
    for i,j,k in I.combinations(range(9),3):
        if abs(np.linalg.det(Q[[i,j,k]]))<1e-9:
            l=np.cross(Q[i],Q[j]);lines.add(frozenset(m for m in range(9) if abs(l@Q[m])<1e-9))
    lines=sorted(map(sorted,lines));rng=np.random.default_rng(1);ch={}
    W=rng.normal(size=(300000,3))*np.exp(rng.normal(size=(300000,3)));S=np.sign(W@Q.T).astype(int)
    for w,s in zip(W,S):
        k=tuple(s*s[0]); m=np.abs(Q@w).min()/np.abs(Q@w).max()
        if k not in ch or m>ch[k][0]: ch[k]=(m,w*s[0])
    for sg,(m,w) in sorted(ch.items()):
        R=Q*np.array(sg)[:,None];R=R/(R@w)[:,None]
        b=np.linalg.svd(w[None])[2][1:];xy=R@b.T;xy=xy-xy.mean(0)
        # affine normalisation (whitening) for numerics
        L=np.linalg.cholesky(np.linalg.inv(xy.T@xy/9));xy=xy@L
        R=np.c_[xy,np.ones(9)]
        seg=[]
        for l in lines:
            f=np.cross(R[l[0]],R[l[1]]);v=R@f
            if (v>-1e-9).all() or (v<1e-9).all(): continue
            d=xy[l[1]]-xy[l[0]];seg.append(sorted(l,key=lambda i:xy[i]@d))
        HV=[i for i in range(9) if linprog(np.zeros(8),A_eq=np.delete(R,i,0).T,b_eq=R[i],bounds=[(0,None)]*8,method='highs').status!=0]
        yield N,tuple(map(int,sg)),R,seg,HV
def variants(N,sg,R,seg,HV):
    # split a 4-point inner line into two 3-point sub-segments
    four=[s for s in seg if len(s)==4]
    for f in four:
        rest=[s for s in seg if s is not f];tr=[[p for p in f if p!=q] for q in f]
        for a,b in I.combinations(tr,2): yield N,sg,R,rest+[a,b],HV
def compat(R,seg):
    n=len(seg)
    def comp(a,b_):
        A,B=seg[a],seg[b_]
        if len(set(A)&set(B))>=2: return False
        f=np.cross(R[A[0]],R[A[1]]);g=np.cross(R[B[0]],R[B[1]])
        fb=[f@R[B[0]],f@R[B[-1]]];ga=[g@R[A[0]],g@R[A[-1]]]
        if not((min(fb)<1e-9<max(fb)+2e-9) and (min(ga)<1e-9<max(ga)+2e-9)): return True
        return any(abs(z)<1e-9 for z in ga) and any(abs(z)<1e-9 for z in fb)
    C=[[a==b or comp(a,b) for b in range(n)] for a in range(n)]
    return [c for r in range(0,n+1) for c in I.combinations(range(n),r) if all(C[a][b] for a in c for b in c)]
def build(R,seg,slots,ths,extra=()):
    """slots: (lines,ties). extra: list of (point,position k): additional copy inserted in the chain before slot k ties (position = slot index)"""
    cop=[[i] for i in range(9)];pts=list(range(9));tight=[];cur=[0]*9
    for k,(s,T) in enumerate(slots):
        for p,kk in extra:
            if kk==k: cop[p].append(len(pts));pts.append(p);cur[p]+=1
        row=[]
        for i in range(9):
            on={cop[i][cur[i]]}
            if i in T: cop[i].append(len(pts));pts.append(i);cur[i]+=1;on.add(cop[i][cur[i]])
            row.append(on)
        tight.append(row)
    M=len(pts);L=[(j,k) for k,(s,T) in enumerate(slots) for j in s];nv=2*M+3*len(L);Aeq=[];Aub=[]
    for l,(j,k) in enumerate(L):
        on=set().union(*[tight[k][i] for i in seg[j]])
        for m in range(M):
            row=np.zeros(nv);row[2*m]=ths[k][0];row[2*m+1]=ths[k][1];row[2*M+3*l:2*M+3*l+3]=R[pts[m]]
            (Aeq if m in on else Aub).append(row)
    return pts,L,np.array(Aeq),np.array(Aub)
def infeas(R,seg,slots,ths,extra=()):
    pts,L,E,U=build(R,seg,slots,ths,extra)
    nv=E.shape[1];m=len(U)
    A=sp.hstack([sp.csr_matrix(-U),-sp.identity(m)]).tocsr();Eq=sp.csr_matrix(np.hstack([E,np.zeros((len(E),m))]))
    r=linprog(np.r_[np.zeros(nv),np.ones(m)],A_ub=A,b_ub=-np.ones(m),A_eq=Eq,b_eq=np.zeros(len(E)),bounds=[(-1e5,1e5)]*nv+[(0,None)]*m,method='highs')
    return (r.fun if r.status==0 else 1e3),(r.x[:nv] if r.status==0 else None)
def thetas(z):
    # first interior slot ratio: (e^-.. , ..) ordered along s from (0,1) to (1,0); middle normalised
    r=[1.0]
    for a in z: r.append(r[-1]*np.exp(np.exp(a)))
    r=np.array(r);g=np.exp(np.log(r).mean());r=r/g
    return [(0,1)]+[(x**.5,x**-.5) for x in r]+[(1,0)]
def work(job):
    R,seg,slots,extra,info=job;K=len(slots)-2
    best=(1e9,None)
    grid=[()] if K<=1 else list(I.product((-1.2,0,1.0),repeat=K-1))
    for z in grid:
        f,x=infeas(R,seg,slots,thetas(z),extra)
        if f<best[0]: best=(f,z)
        if f<1e-7: return best+(info,slots,extra)
    if K>1:
        r=minimize(lambda z:infeas(R,seg,slots,thetas(np.clip(z,-6,3)),extra)[0],best[1],method='Nelder-Mead',options=dict(maxfev=40*(K-1),xatol=1e-3,fatol=1e-6))
        if r.fun<best[0]: best=(r.fun,tuple(np.clip(r.x,-6,3)))
    return best+(info,slots,extra)
def jobs(K,total,TIE,nextra=0):
    for t in ((r5-1)/2,(-r5-1)/2):
        for N,sg,R,seg,HV in (x for c in charts(t) for x in variants(*c)):
            n=len(seg);cl=compat(R,seg);cls=set(cl)
            def ties(c):
                for r in range(1,TIE+1):
                    for T in I.combinations(HV,r):
                        if all(set(T)&set(seg[j]) for j in c) and all(any(not (set(T)-{p})&set(seg[j]) for j in c) for p in T): yield T
            def rec(rest,m):
                if len(m)==K: yield rest,m;return
                for c in cl:
                    if c and set(c)<=rest:
                        for T in ties(c): yield from rec(rest-set(c),m+[(c,T)])
            for rest,m in rec(frozenset(range(n)),[]):
                if sum(len(T) for _,T in m)>total-11-nextra: continue
                for s0 in cl:
                    if not set(s0)<=rest: continue
                    s1=tuple(sorted(rest-set(s0)))
                    if s1 not in cls or (s0,m)>(s1,m[::-1]): continue
                    slots=[(s0,())]+m+[(s1,())]
                    for ex in ([()] if not nextra else [((p,k),) for p in HV for k in range(0,K+3)]):
                        if ex and ex[0][1]>K+1: continue
                        d=lambda c:[''.join(N[i] for i in seg[j]) for j in c]
                        yield R,seg,slots,ex,(t,sg,''.join(N[i] for i in HV),[(d(c),[N[p] for p in T]) for c,T in slots])
if __name__=="__main__":
    K,total,TIE,ne=map(int,sys.argv[1:5]);J=list(jobs(K,total,TIE,ne));print("jobs",len(J),flush=True)
    res=[];t0=time.time()
    with Pool(4) as p:
        for r in p.imap_unordered(work,J,chunksize=4):
            res.append(r)
            if r[0]<1e-6: print("FOUND",r[1],r[3+0] if 0 else r[2],r[4],flush=True)
            if len(res)%500==0: print(len(res),time.time()-t0,flush=True)
    res.sort(key=lambda r:r[0]);print("best",[(round(r[0],4),r[1],r[2]) for r in res[:12]])
    pickle.dump(res,open("r14_%d_%d_%d_%d.pkl"%(K,total,TIE,ne),"wb"))
