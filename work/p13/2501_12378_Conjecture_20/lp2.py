import numpy as np, sys
from scipy.optimize import linprog
from spectra import words
from cand import rule
NM=['span','outX','midX_lo','midX_hi','one1edge','oneMidEdge','bndFirst','bndLast_','sin_mid']
def F(w,h):
    s=sum(1 for c,a in w if a==0); t=0;i=0; v=np.zeros(6); u=None
    for c,a in w:
        if a==0:
            i+=1
            m=sum(h(p) for p in range(t+1,t+c+1))*(c-1)/c
            if u is None: u=t
            last=t+c
            if i==1 or i==s: v[4]+=m
            else: v[5]+=m
        else:
            for e in range(t+1,t+c):
                if i==0: v[1]+=h(e)
                elif i==s: v[1]+=h(e+1)
                else:
                    # near / far index relative to the centre: use average and i/s-weighted shift
                    v[2]+=(h(e)+h(e+1))/2; v[3]+=((s-i)*h(e)+i*h(e+1))/s
        t+=c
    v[0]=sum(h(p) for p in range(u+1,last+1))
    return v
def rows(n,r,k,mu):
    W=words(n+1,n+1-k,n+1-r); th=np.pi/(n+2); h=lambda p:np.sin(th*p); lam=2-2*np.cos(th)
    p0={w:float(np.prod([c for c,a in w if a==0])) for w in W}; f={w:F(w,h) for w in W}
    R=[];P=[]
    for w in W:
        dg,mv=rule(w)
        x=(dg-mu*lam)*f[w]
        for v in mv: x=x-(p0[v]/p0[w])*f[v]
        R.append(x);P.append(f[w])
    return np.array(R),np.array(P)
def solve(cases,mu):
    A=[];b=[]
    for c in cases:
        R,P=rows(*c,mu); A+=[-R,-P]; b+=[np.zeros(len(R)),-1e-3*np.ones(len(P))]
    A=np.vstack(A); b=np.concatenate(b)
    return linprog(np.zeros(6),A_ub=A,b_ub=b,bounds=[(-50,50)]*6,method='highs')
if __name__=="__main__":
    for s in (2,3):
        for k in (1,2,3):
            for ns in ([6],[8],[10],[12],[6,8,10]):
                cs=[(n,s+k,k) for n in ns if len(words(n+1,n+1-k,n+1-s-k))<9000 and n+1>=s+k]
                if not cs: continue
                lo,hi=0,8
                x=None
                while hi-lo>.02:
                    mid=(lo+hi)/2; q=solve(cs,mid)
                    if q.status==0: lo=mid;x=q.x
                    else: hi=mid
                print("s",s,"k",k,ns,"mu",round(lo,2),None if x is None else np.round(x/abs(x[0]) if x[0] else x,3),flush=True)
