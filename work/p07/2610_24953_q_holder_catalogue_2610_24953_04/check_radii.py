# Numerical check of the counterexample (phi=1/10, eps=1/100), using the exact primitive.
# Prints clusters of maximising radii (r>0) over a grid of centres, and the roots of
# r cos(r-j*phi)=sin(r-j*phi) that the proof predicts.
import numpy as np
phi,eps=.1,.01; P=2*np.pi+2*phi; s=np.sin(phi-eps)/eps
g0=-np.cos(eps-phi)+s*eps**2/2
def G(x):
    a=np.abs((x+P/2)%P-P/2)
    return np.where(a<=eps, g0-s*a*a/2, -np.cos(a-phi))
def f(x):
    z=(x+P/2)%P-P/2; a=np.abs(z)
    return np.sign(z)*np.where(a<=eps,-s*a,np.sin(a-phi))
r=np.arange(1,400001)*(P/400000); out={}
xs=np.concatenate([np.linspace(-P/2,P/2,1603)[1:-1],np.linspace(-.03,.03,201)+1e-6])
for x in xs:
    A=(G(x+r)-G(x-r))/(2*r); k=A.argmax()
    v=0.0 if A[k]<=f(x)+1e-10 else round(float(r[k]),3)
    out[v]=out.get(v,0)+1
print('radii found',sorted(out.items()))
def root(j,k):
    lo,hi=1e-9,20
    for _ in range(200):
        m=(lo+hi)/2
        if m-np.arctan(m)<j*phi+k*np.pi: lo=m
        else: hi=m
    return lo
print('predicted',0,root(1,0),root(1,1),root(2,1))
