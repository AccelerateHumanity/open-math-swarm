# odd periodic f: sin(x-phi) on [eps,P-eps], odd decreasing smooth transition on (-eps,eps). Range of r_f (= joint range, f odd)
import numpy as np, sys
from collections import Counter
def run(phi,eps,kind):
    P=2*np.pi+2*phi
    def f(x):
        x=(np.asarray(x)+P/2)%P-P/2; a=np.abs(x)
        v=np.sin(a-phi); vb=np.sin(eps-phi)
        if kind=='sin': t=vb*np.sin(np.pi*a/(2*eps))        # continuous (Lipschitz)
        else:           t=v*np.sin(np.pi/2*np.sin(np.pi*a/2/eps)**1)  # smoother
        return np.sign(x)*np.where(a<eps,t,v)
    # antiderivative (even) by fine grid
    N=400000; g=np.linspace(0,P,N+1); d=P/N
    m=f((g[:-1]+g[1:])/2); F=np.concatenate([[0],np.cumsum(m)*d]); 
    Fx=lambda x: np.interp(np.mod(x,P),g,F)
    r=np.linspace(0,2*P,60001)[1:]
    out=[]
    xs=np.concatenate([np.linspace(0,P,2001)[1:-1]+1e-4,np.linspace(-3*eps,3*eps,203)+1e-5])
    for x in xs:
        A=(Fx(x+r)-Fx(x-r))/(2*r); i=A.argmax()
        out.append((x, r[i] if A[i]>f(x)+1e-9 else 0.0, min(abs(A[i]-f(x)),9)))
    c=Counter(round(o[1],2) for o in out)
    print('phi',phi,'eps',eps,kind,sorted(c.items()))
for phi in (np.pi/32,.2,.4):
  for e in (.02,.005): 
    for k in ('sin','s2'): run(phi,phi*e*10 if e==.02 else phi*e*4,k)
