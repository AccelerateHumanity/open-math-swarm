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
        # segments with interior / endpoints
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
        hullinfo=len(inner)
        sols=0
        for s0 in cl:
            for s1 in cl:
                if s0>s1 or set(s0)&set(s1): continue
                rest=[i for i in range(n) if i not in s0 and i not in s1]
                if not rest:
                    r=lp(R,seg,[(s0,(0,1),None),(s1,(1,0),None)],9)
                    if r is not None: print("FOUND 11",sg,[N[i] for i in []],desc(N,seg,s0),desc(N,seg,s1),flush=True); out.append((11,t,sg,s0,s1,None))
                    continue
                if maxextra>=1 and tuple(rest) in cls:
                    for p in set.intersection(*[set(inner[i]) for i in rest]):
                        r=lp(R,seg,[(s0,(0,1),None),(s1,(1,0),None),(rest,(1,1),p)],10)
                        if r is not None: print("FOUND 12",sg,desc(N,seg,s0),desc(N,seg,s1),"mid",desc(N,seg,rest),"dbl",N[p],flush=True); out.append((12,t,sg,s0,s1,(rest,p)))
        print("chart",sg,"inner",[''.join(N[i] for i in s) for s in seg],"maxclique",max(map(len,cl)),"cliques",len(cl))
def desc(N,seg,s): return [''.join(N[i] for i in seg[j]) for j in s]
def lp(R,seg,slots,npts):
    # vars: u,v per point (extra points appended), 3 per line
    L=[(j,th,p) for s,th,p in slots for j in s]
    nv=2*npts+3*len(L);Aeq=[];Aub=[];bub=[]
    dbl=[p for _,_,p in slots if p is not None]
    q=[R[i] for i in range(9)]+[R[p] for p in dbl]
    for k,(j,th,p) in enumerate(L):
        for i in range(npts):
            row=np.zeros(nv);row[2*i]=th[0];row[2*i+1]=th[1];row[2*npts+3*k:2*npts+3*k+3]=q[i]
            on = (i in seg[j]) if i<9 else False
            if i>=9: on = (dbl[i-9]==p)
            elif i in dbl and i in seg[j]:
                on=True
                # for lines in other slots through a doubled point, copy 'i' is the tight one
            if on: Aeq.append(row)
            else: Aub.append(-row);bub.append(-1)
    if not L: return None
    r=linprog(np.zeros(nv),A_ub=np.array(Aub) if Aub else None,b_ub=bub if Aub else None,A_eq=np.array(Aeq),b_eq=np.zeros(len(Aeq)),bounds=[(None,None)]*nv,method='highs')
    if r.status!=0: return None
    return r.x
if __name__=="__main__":
    out=[]
    for t in ((r5-1)/2,(-r5-1)/2): run(t,1,out)
    print(len(out))
