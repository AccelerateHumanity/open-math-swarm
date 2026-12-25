"""Independent check: FULL host (19 components, b=P^4,Q=P^2) for star patterns with k in-leaves, l out-leaves.
t(v) computed exactly from degrees using the block structure."""
import numpy as np, sys, random
from fractions import Fraction as Fr
def build(k,l,seed):
    # datum: u' leaf, a' centre, e' another leaf, H = triangle z->z+1
    lv=[-1]*k+[1]*l; u,e=lv[0],lv[-1]      # leaf offsets relative to the centre
    h,m=3,19; rnd=random.Random(seed)
    x={(g,i):rnd.randint(1,XM) for g in range(3) for i in range(m)}
    al={g:(g-u)%3 for g in range(3)}; ep={g:(g-u+e)%3 for g in range(3)}
    J={};ty={};r=1
    for g in range(3):
        for s in 'SAE':
            for i in range(m):
                T=(s,g,i); J[T]=(i,(i+r)%m); ty[T]=ep[g] if s=='E' else al[g]
            r+=1
    return m,x,al,ep,J,ty
def nbsum(f,d,data,P,Q):
    """sum of f over neighbours whose type is own type + d"""
    m,x,al,ep,J,ty=data; o={}
    tot={T:int(a.sum()) for T,a in f.items()}
    om=np.zeros((P,P+1),dtype=np.int64)
    for p in range(1,P+1):
        if p<=P//2: om[p-1,:p]=1
        else: om[p-1,P+1-p:]=1
    for (g,i) in x:
        X=('X',g,i); z=(g+d)%3
        base=tot[('X',z,i)]
        for T in J:
            if ty[T]==z and i in J[T] and not(T[0] in'SA' and T[1:]==(g,i)): base+=tot[T]
        a=np.full(f[X].shape,base,dtype=np.int64)
        if al[g]==z:
            a+=(om@f[('S',g,i)])[:,None]
            a+=tot[('A',g,i)]-f[('A',g,i)][None,:]
        o[X]=a
        for s in 'SAE':
            T=(s,g,i); z=(ty[T]+d)%3; a=np.zeros(f[T].shape,dtype=np.int64)
            for j in J[T]:
                if s in 'SA' and (z,j)==(g,i): continue
                a+=tot[('X',z,j)]
            if s=='S' and z==g: a+=om.T@f[X].sum(axis=1)
            if s=='A' and z==g: a+=tot[X]-f[X].sum(axis=0)
            if s in 'SA' and ep[g]==z:
                c=np.concatenate([[0],np.cumsum(f[('E',g,i)])])
                a+= c[np.arange(1,P+2)*Q] if s=='S' else c[1:]
            if s=='E' and al[g]==z:
                fa=f[('A',g,i)]; a+=fa.sum()-np.concatenate([[0],np.cumsum(fa)])[:-1]
                fs=f[('S',g,i)]; cs=np.concatenate([[0],np.cumsum(fs)])
                j=np.arange(1,len(a)+1); rr=(j+Q-1)//Q      # least r with j<=rQ
                a+=cs[-1]-cs[np.minimum(rr-1,P+1)]
            o[T]=a
    return o
def ff(a,k):
    r=np.ones_like(a)
    for i in range(k): r=r*(a-i)
    return r
def Ls(k,l,data):
    m,x,al,ep,J,ty=data
    # L_T(x) from first principles
    def deg(T,d,half=True):
        z=(ty[T]+d)%3 if T[0]!='X' else (T[1]+d)%3
        js=J[T] if T[0]!='X' else (T[2],)
        return sum(Fr(x[z,j])*(Fr(1,2) if T[0]=='S' and (z,j)==(T[1],T[2]) else 1) for j in js)
    def wt(T,z,j,d): return Fr(x[z,j])*(Fr(1,2) if T[0]=='S' and (z,j)==(T[1],T[2]) else 1)
    L={}
    for T in [('X',g,i) for (g,i) in x]+list(J):
        z0=T[1] if T[0]=='X' else ty[T]; js=(T[2],) if T[0]=='X' else J[T]
        v=deg(T,-1)**k*deg(T,1)**l
        if k: v+=k*sum(wt(T,(z0+1)%3,j,1)*Fr(x[z0,j])**(k-1)*Fr(x[(z0+2)%3,j])**l for j in js)
        if l: v+=l*sum(wt(T,(z0-1)%3,j,-1)*Fr(x[(z0-2)%3,j])**k*Fr(x[z0,j])**(l-1) for j in js)
        L[T]=v
    return L
def run(k,l,P,seed=1):
    data=build(k,l,seed); m,x,al,ep,J,ty=data; b,Q=P**4,P**2; N=P*b
    one={}
    for (g,i),c in x.items():
        one[('X',g,i)]=np.ones((P,c*b),dtype=np.int64); one[('S',g,i)]=np.ones(P+1,dtype=np.int64)
        one[('A',g,i)]=np.ones(c*b,dtype=np.int64); one[('E',g,i)]=np.ones(c*b,dtype=np.int64)
    out=nbsum(one,1,data,P,Q); inn=nbsum(one,-1,data,P,Q)
    t={T:ff(inn[T],k)*ff(out[T],l) for T in one}
    if k: # v an in-leaf: centre is an out-neighbour
        w=nbsum({T:k*ff(inn[T]-1,k-1)*ff(out[T],l) for T in one},1,data,P,Q)
        for T in t:t[T]=t[T]+w[T]
    if l:
        w=nbsum({T:l*ff(inn[T],k)*ff(out[T]-1,l-1) for T in one},-1,data,P,Q)
        for T in t:t[T]=t[T]+w[T]
    # overflow guard: every partial sum is at most (k+l+1)*D^(k+l), D = max degree
    D=max(max(int(out[T].max()),int(inn[T].max())) for T in one)
    if (k+l+1)*D**(k+l)>=2**63: print(f"k={k} l={l} P={P}: int64 overflow possible, skipped"); return
    L=Ls(k,l,data)
    bad={s:0 for s in 'XSAE'}; badlev=0
    for T,a in t.items():
        if T[0]=='X':
            bad['X']+=int((np.diff(a,axis=1)>=0).sum())            # decreasing in v
            badlev+=int((a[1:].min(axis=1)<=a[:-1].max(axis=1)).sum())
        elif T[0]=='E': bad['E']+=int((np.diff(a)>=0).sum())
        else: bad[T[0]]+=int((np.diff(a)<=0).sum())
    err=max(float(np.abs(a/float(N)**(k+l)/float(L[T])-1).max()) for T,a in t.items())
    al_=np.sort(np.concatenate([a.ravel() for a in t.values()])); 
    print(f"k={k} l={l} P={P} |V|={len(al_)} viol(sameLevel,S,A,E)={bad} viol(levels)={badlev} "
          f"distinct L_T {len(set(L.values()))}/{len(L)} max|t/(L N^(f-1))-1|={err:.4f} *P={err*P:.3f} repeated values={int((np.diff(al_)==0).sum())}",flush=True)
XM=10**6
for k,l in [(1,1),(0,2),(2,0),(1,2),(2,1),(0,3),(3,0),(2,2),(0,4)]:
    L=Ls(k,l,build(k,l,7)); print('L_T at random x<=1e6',(k,l),len(set(L.values())),'of',len(L),flush=True)
XM=30
for k,l in [(1,1),(0,2),(2,0)]:
    for P in (4,6,8): run(k,l,P)
XM=1
for k,l in [(1,2),(0,3)]:
    for P in (4,6,8,10,12): run(k,l,P)
