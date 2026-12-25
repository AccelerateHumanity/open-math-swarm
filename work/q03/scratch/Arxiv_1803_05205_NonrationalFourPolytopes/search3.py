# polytopes encoded by an edge projection: P -> conv of 9-point Perles configuration (golden ratio)
import numpy as np, itertools, sys
from scipy.optimize import linprog
r5=5**.5
def config(t):
    P=dict(X=(1,0,0),Y=(0,1,0),Z=(0,0,1),A=(1,1,1),B=(1,1+t,1),C=(0,1,1),D=(t,1,1),E=(t,1+t,1),F=(1,1,0))
    return P
def run(t,maxextra,out):
    P=config(t);N=list(P);Q=np.array([P[n] for n in N],float)
    lines=set()
    for i,j,k in itertools.combinations(range(9),3):
        if abs(np.linalg.det(Q[[i,j,k]]))<1e-9:
            l=np.cross(Q[i],Q[j]);lines.add(frozenset(m for m in range(9) if abs(l@Q[m])<1e-9))
    lines=sorted(map(sorted,lines))
    print("t",t,"lines",[''.join(N[i] for i in l) for l in lines])
    # charts: sign vectors
    rng=np.random.default_rng(1);charts={}
    for _ in range(400000//100):
        W=rng.normal(size=(100,3))*np.exp(rng.normal(size=(100,3)))
        S=np.sign(W@Q.T).astype(int)
        for w,s in zip(W,S):
            k=tuple(s*s[0])
            if k not in charts: charts[k]=w*s[0]
    print("charts",len(charts))
    for sg,w in sorted(charts.items()):
        R=Q*np.array(sg)[:,None]; R=R/(R@w)[:,None]
        # affine coords
        inner=[]
        for l in lines:
            f=np.cross(R[l[0]],R[l[1]]);v=R@f
            if (v>-1e-9).all() or (v<1e-9).all(): continue
            inner.append(l)
        hl=[l for l in lines if l not in inner]
        # hull vertices: extreme points of R
        HV=[]
        for i in range(9):
            o=[j for j in range(9) if j!=i]
            rr=linprog(np.zeros(8),A_eq=np.array([R[j] for j in o]).T,b_eq=R[i],bounds=[(0,None)]*8,method='highs')
            if rr.status!=0: HV.append(i)
        b=np.linalg.svd(w[None])[2][1:]
        xy=R@b.T
        b=np.linalg.svd(w[None])[2][1:]
        xy=R@b.T
        seg=[]
        for l in inner:
            d=xy[l[1]]-xy[l[0]];o=sorted(l,key=lambda i:xy[i]@d);seg.append(o)
        def comp(a,b_):
            A,B=seg[a],seg[b_]
            # intersection point
            f=np.cross(R[A[0]],R[A[1]]);g=np.cross(R[B[0]],R[B[1]])
            fb=[f@R[B[0]],f@R[B[-1]]];ga=[g@R[A[0]],g@R[A[-1]]]
            touches=fb[0]*fb[1]<1e-12 and ga[0]*ga[1]<1e-12
            touches=(min(fb)<1e-9<max(fb)+2e-9) and (min(ga)<1e-9<max(ga)+2e-9)
            if not touches: return True
            endA=any(abs(z)<1e-9 for z in ga);endB=any(abs(z)<1e-9 for z in fb)
            return endA and endB
        n=len(inner);C=[[a==b or comp(a,b) for b in range(n)] for a in range(n)]
        cl=[c for r in range(0,n+1) for c in itertools.combinations(range(n),r) if all(C[a][b] for a in c for b in c)]
        cls=set(cl)
        K=MID
        import itertools as I
        def rec(rest,mids):
            # enumerate ordered assignments of K interior slots
            if len(mids)==K: yield rest,mids; return
            for c in cl:
                if c and set(c)<=rest:
                    for ties in tieopts(c): yield from rec(rest-set(c),mids+[(c,ties)])
        def tieopts(c):
            # minimal sets of points hitting all the lines of c, size<=TIE
            for r in range(1,TIE+1):
                for T in I.combinations(HV,r):
                    if all(set(T)&set(inner[j]) for j in c) and all(any(not (set(T)-{p})&set(inner[j]) for j in c) for p in T): yield T
        full=set(range(n))
        for rest,mids in rec(full,[]):
            ext=sum(len(T) for _,T in mids)
            if ext>MAXX: continue
            for s0 in cl:
                if not set(s0)<=rest: continue
                s1=tuple(sorted(rest-set(s0)))
                if s1 not in cls: continue
                if (s0,mids)>(s1,mids[::-1]): continue
                CNT[0]+=1
                for th in (THS if MID!=2 else [[(1,2.0**k),(2.0**k,1)] for k in KS]):
                    r=lp(R,seg,[(s0,())]+mids+[(s1,())],[(0,1)]+th+[(1,0)],n)
                    if r is not None:
                        print("FOUND",11+ext,"hull","".join(N[i] for i in HV),t,tuple(map(int,sg)),desc(N,seg,s0),[(desc(N,seg,c),[N[p] for p in T]) for c,T in mids],desc(N,seg,s1),th,flush=True)
                        out.append((11+ext,t,tuple(map(int,sg)),s0,mids,s1,th,r));break
        continue
        print("chart",sg,"inner",[''.join(N[i] for i in s) for s in seg],"maxclique",max(map(len,cl)),"cliques",len(cl))
def desc(N,seg,s): return [''.join(N[i] for i in seg[j]) for j in s]
def lp(R,seg,slots,ths,n,ret=False):
    cop=[[i] for i in range(9)];pts=list(range(9))
    for s,T in slots:
        for p in T: cop[p].append(len(pts));pts.append(p)
    cur=[0]*9;tight=[]
    for s,T in slots:
        tight.append([{cop[i][cur[i]]}|({cop[i][cur[i]+1]} if i in T else set()) for i in range(9)])
        for p in T: cur[p]+=1
    np_=len(pts)
    L=[(j,k) for k,(s,T) in enumerate(slots) for j in s]
    nv=2*np_+3*len(L);Aeq=[];Aub=[]
    for l,(j,k) in enumerate(L):
        on=set().union(*[tight[k][i] for i in seg[j]])
        for m in range(np_):
            row=np.zeros(nv);row[2*m]=ths[k][0];row[2*m+1]=ths[k][1];row[2*np_+3*l:2*np_+3*l+3]=R[pts[m]]
            (Aeq if m in on else Aub).append(row)
    # quick kill: rank argument via LP
    r=linprog(np.zeros(nv),A_ub=-np.array(Aub),b_ub=-np.ones(len(Aub)),A_eq=np.array(Aeq),b_eq=np.zeros(len(Aeq)),bounds=[(None,None)]*nv,method='highs')
    if r.status!=0: return None
    return (pts,L,r.x) 
CNT=[0];KS=(0.3,1,2,4)
if __name__=="__main__":
    out=[]
    MID=int(sys.argv[1]);TIE=int(sys.argv[2]);MAXX=int(sys.argv[3])
    if MID==0: THS=[[]]
    if MID==1: THS=[[(1,1)]]
    if MID==2: THS=[[(1,2**k),(2**k,1)] for k in (1,.2,3)]
    for t in ((r5-1)/2,(-r5-1)/2): run(t,1,out);print(CNT)
    print(len(out));import pickle;pickle.dump(out,open('outh_%s.pkl'%'_'.join(sys.argv[1:]),'wb'))
