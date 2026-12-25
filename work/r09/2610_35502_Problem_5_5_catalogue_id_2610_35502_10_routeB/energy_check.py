# Numerical check of  V_{j-1}-V_j >= D_j(cos)/8  (all quantities per unit mass, unit r_j)
import numpy as np
def run(ks,th):
    c,s=np.cos(th),np.sin(th); pts=np.zeros((1,2)); r=1.0
    M=2**20; x=np.linspace(-2,2,M,endpoint=False); h=x[1]-x[0]
    def g(pts,r):
        out=np.zeros(M); f=lambda y:np.maximum(y,0)
        z=pts@np.array([c,s])
        for w in z:
            lo=int((w-2*r+2)/h)-2; hi=int((w+2*r+2)/h)+2; lo=max(lo,0); hi=min(hi,M); y=(x[lo:hi]-w)/r
            out[lo:hi]+=(f(y)-f(y-c)-f(y-s)+f(y-c-s))/(c*s)
        return out
    V=lambda G:h*np.sum(1-1/(1+G)**2)
    G=g(pts,r); v=V(G); res=[]
    for k in ks:
        a=np.arange(k)*r/k; A,B=np.meshgrid(a,a); off=np.stack([A.ravel(),B.ravel()],1)
        pts=(pts[:,None,:]+off[None]).reshape(-1,2); r/=k*k
        G=g(pts,r); w=V(G); E=1/(1+G); sh=int(round(r*c/h))
        D=h*np.sum((E-np.roll(E,sh))**2)
        res.append((round(v-w,4),round(D/8,4),round(h*np.sum(G>1e-9),3),round(h*G.sum(),3))); v=w
    return res
for ks in([2]*6,[3]*4,[2,5,2],[10,4],[30],[4,10]):
    for th in(0.3,0.7,1.1,2.0,np.arctan(.5)): 
        R=run(ks,th); assert all(a>=b-2e-3 for a,b,_,_ in R); print(ks,round(th,2),R)
