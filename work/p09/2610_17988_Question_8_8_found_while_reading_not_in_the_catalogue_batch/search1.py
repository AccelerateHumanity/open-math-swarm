# Search: Ziegler family R(Q) (Clarke Ex. 9.2): phi = (1+t+t^2) f chi0 + t f chi1, f = h*_Q/(1+t), p = dim Q + 3, q = 1.
# Q = one-row HNF simplex conv{0,e_1..e_{r-1},(a,N)}. Compute which odd m <= M give effective phi_{mP} (section formula).
import itertools, sys
import numpy as np
from math import gcd
def pmul(a,b): return list(np.convolve(np.array(a,dtype=object),np.array(b,dtype=object)))
def ppow(a,e):
    r=[1]
    for _ in range(e): r=pmul(r,a)
    return r
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def hstar(a,N):
    r=len(a)+1; h=[0]*(r+1)
    for k in range(N):
        lam=[(-k*ai)%N for ai in a]  # numerators /N
        s=sum(lam)+k
        l0=(-s)%N
        h[(s+l0)//N]+=1
    return h
def divide1pt(h):  # h/(1+t), exact or None
    q=[];c=list(h)
    for i in range(len(c)-1):
        q.append(c[i]); c[i+1]-=c[i]
    return q if c[-1]==0 else None
def effset(c0,c1,p,q,M):
    E=[]
    for m in range(1,M+1,2):
        J=[1]*m; Ev=[1 if j%2==0 else 0 for j in range(m)]; Od=[1 if j%2 else 0 for j in range(m)]
        X,Y=[1],[0]
        for _ in range(q): X,Y=padd(pmul(X,Ev),pmul(Y,Od)),padd(pmul(X,Od),pmul(Y,Ev))
        Jp=ppow(J,p)
        A=pmul(Jp,padd(pmul(c0,X),pmul(c1,Y))); B=pmul(Jp,padd(pmul(c0,Y),pmul(c1,X)))
        if all(x>=0 for x in A[::m]) and all(x>=0 for x in B[::m]): E.append(m)
    return E
if __name__=='__main__':
    rmax=int(sys.argv[1]); Nmax=int(sys.argv[2]); M=int(sys.argv[3])
    seen={}
    for r in range(2,rmax+1):
        for N in range(2,Nmax+1):
            for a in itertools.combinations_with_replacement(range(N),r-1):
                if gcd(N,*a)!=1 and False: pass
                h=hstar(a,N)
                while len(h)>1 and h[-1]==0: h.pop()
                f=divide1pt(h)
                if f is None or min(f)>=0: continue
                key=(tuple(f),r)
                if key in seen: continue
                c0=pmul([1,1,1],f); c1=pmul([0,1],f)
                E=effset(c0,c1,r+3,1,M)
                seen[key]=E
                print(r,N,a,'h*',h,'f',f,'E<=%d'%M,E,flush=True)
