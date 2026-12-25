"""Numerical sanity checks of the lemmas in writeup.md (exact definitions, random slopes)."""
import numpy as np
rng=np.random.default_rng(1)
def h(u,t): return np.clip(np.minimum(np.minimum(u/t,1.0),(1+t-u)/t),0,None)
def corners(ks):
    A=np.array([0.0]); s=1.0
    for k in ks:
        A=(A[:,None]+s*np.arange(k)/k).ravel(); s/=k*k
    return A,s
def g(x,t,ks):
    A,s=corners(ks); a=(A[:,None]+t*A[None,:]).ravel()
    o=np.sort(a); r=np.zeros_like(x)
    lo=np.searchsorted(o,x-(1+t)*s,'left'); hi=np.searchsorted(o,x,'right')
    for q in range(len(x)): r[q]=h((x[q]-o[lo[q]:hi[q]])/s,t).sum()
    return r,hi-lo
# 1. g_n = g_{n+1} * nu
e1=0
for ks in [(2,3),(3,5),(2,2,4),(5,6)]:
    t=rng.uniform(.1,1); x=rng.uniform(0,1+t,60); k=ks[-1]; s=corners(ks[:-1])[1]
    a,b=np.meshgrid(range(k),range(k)); z=(s*(a+t*b)/k**2).ravel()
    e1=max(e1,abs(g(x,t,ks[:-1])[0]-np.mean([g(x-zz,t,ks)[0] for zz in z],axis=0)).max())
print("averaging identity error",e1)
# 2. shift identity f(x+z)-f(x) = Enter - Lost
e2=0
for ks in [(2,9),(3,12),(2,3,12)]:
    for _ in range(5):
        t=rng.uniform(.1,1); k=ks[-1]; j0=2; m=round(t*j0); A,s=corners(ks[:-1]); a=(A[:,None]+t*A[None,:]).ravel()
        x=rng.uniform(0,1+t,40); z=s*(t*j0-m)/k
        I,J=np.meshgrid(range(-1,k+j0+1),range(-j0-1,k+1),indexing='ij'); old=(I>=0)&(I<k)&(J>=0)&(J<k)
        new=(I>=m)&(I<k+m)&(J>=-j0)&(J<k-j0); sg=new.astype(int)-old.astype(int)
        w=k*k*(x[:,None]-a[None,:])/s
        d=np.zeros(len(x))
        for i,j,c in zip(I[sg!=0],J[sg!=0],sg[sg!=0]): d+=c*h(w-k*(i+t*j),t).sum(1)
        e2=max(e2,abs(g(x+z,t,ks)[0]-g(x,t,ks)[0]-d).max())
print("shift identity error",e2)
# 3. energy <= 16 n
for ks in [(2,),(7,),(20,),(2,2,2),(3,4,2),(2,5,3),(30,),(5,6)]:
    A,s=corners(ks); X,Y=[v.ravel() for v in np.meshgrid(A,A)]; S=0
    for p in range(len(X)):
        d=np.maximum(abs(X-X[p]),abs(Y-Y[p])); d[p]=np.inf; S+=(1/d).sum()
    print("energy",ks,S*s*s,"<=",16*len(ks))
# 4. double event D and event A, versus rho, and drop of Phi
def events(ks,j0,nt=300,nx=4000):
    k=ks[-1];A,s=corners(ks[:-1]);a0=A;D=Ac=0;dr=0
    for _ in range(nt):
        t=rng.uniform(.05,1);m=round(t*j0);x=rng.uniform(0,1+t,nx)
        a=(A[:,None]+t*A[None,:]).ravel(); en=np.zeros(nx,bool);ea=en.copy();lo=en.copy()
        X,Qi=np.nonzero((x[:,None]>=a-s*.6)&(x[:,None]<=a+s*(1.6+t))); w=k*k*(x[X]-a[Qi])/s
        for j in range(-j0,k):
            # i with w-k(i+tj) in [0,1+t] : at most one for k>=3
            i=np.floor(w/k-t*j); u=w-k*(i+t*j); ok=u<=1+t
            new=(i>=m)&(i<k+m)&(j>=-j0)&(j<k-j0); old=(i>=0)&(i<k)&(j>=0)
            np.logical_or.at(en,X,ok&new&~old); np.logical_or.at(ea,X,ok&new&~old&(h(u,t)>=.5)); np.logical_or.at(lo,X,ok&old&~new)
        D+=(en&lo).mean()*(1+t)/nt; Ac+=(ea&~lo).mean()*(1+t)/nt
        G0=g(x,t,ks[:-1])[0];G1=g(x,t,ks)[0];ph=lambda v:np.where(v<8,v-v*v/16,4)
        dr+=(ph(G0)-ph(G1)).mean()*(1+t)/nt
    return Ac,D,dr
for ks,j0 in [((2,40),1),((2,40),2),((2,40),4),((2,3,40),2),((6,40),2),((2,2,2,40),2),((2,2,2,2,40),2)]:
    Ac,D,dr=events(ks,j0,120,1500); r=j0/ks[-1]; n=len(ks)-1
    print(ks,j0,"A minus D / rho",round(Ac/r,3),"D/(rho^1.5+n rho^2)",round(D/(r**1.5+n*r*r),3),"drop",round(dr,4))
# 5. Step 5 cell count: at least tau*j0*k*w/8 Enter cells start in [alpha, alpha+w-1/k]
worst=9e9
for _ in range(20000):
    t=rng.uniform(.02,1); tau=t*rng.uniform(.3,1); w=rng.uniform(.005,.3)
    kmin=max(12/w,2/(tau*w))
    if kmin>3000 or 2*w>1+t-w: continue
    k=int(rng.uniform(kmin+1,3500)); lo=int(np.ceil(1/tau)); hi=int(min(k/4,k*w/2))
    if hi<lo: continue
    j0=int(rng.integers(lo,min(hi,lo+40)+1)); m=round(t*j0); al=rng.uniform(w,1+t-2*w)
    c=0
    for J,I in ((np.arange(-j0,0)[:,None],None),(None,np.arange(k,k+m)[:,None])):
        if I is None:
            lo_i=np.maximum(np.ceil(k*al-t*J),m); hi_i=np.minimum(np.floor(k*(al+w)-1-t*J),k-1)
            c+=np.maximum(hi_i-lo_i+1,0).sum()
        else:
            lo_j=np.maximum(np.ceil((k*al-I)/t),-j0); hi_j=np.minimum(np.floor((k*(al+w)-1-I)/t),k-j0-1)
            c+=np.maximum(hi_j-lo_j+1,0).sum()
    worst=min(worst,c/(tau*j0*k*w/8))
print("Step 5 count / claimed lower bound, minimum:",worst)
# 6. sum over e in E*, l in L* of 1/|e-l| <= 72 (j0 k)^{3/2}
for k,j0 in [(8,1),(8,2),(40,1),(40,5),(40,10),(60,15)]:
    E=np.array([(i,j) for i in range(k+j0) for j in range(-j0,k) if i>=k or j<0]); L=np.array([(i,j) for i in range(k) for j in range(k) if i<j0 or j>=k-j0])
    S=(1/np.abs(E[:,None]-L[None]).max(2)).sum(); print("S ratio",k,j0,S/(72*(j0*k)**1.5))
