# symmetric trig polynomials psi with D^3 psi = sum A_k (k.h)^3 cos(k.z):
# maximise sum A_k (a k1+(1-a) k2)^3 subject to sum A_k k1^3 cos(k.z) <= 1 for all z
import numpy as np
from scipy.optimize import linprog
def run(K,a,modes=None,l1=False,n=48):
    if modes is None: modes=[(i,j) for i in range(-K,K+1) for j in range(-K,K+1) if i>j and (i+j>0 or (i+j==0 and i>0))]+[(i,i) for i in range(1,K+1)]
    g=2*np.pi*np.arange(n)/n; X,Y=np.meshgrid(g,g,indexing='ij'); X=X.ravel();Y=Y.ravel()
    cols=[];c=[]
    for i,j in modes:
        if i+j==0: continue
        ks=[(i,j)] if i==j else [(i,j),(j,i)]
        cols.append(sum(p**3*np.cos(p*X+q*Y) for p,q in ks)); c.append(sum((a*p+(1-a)*q)**3 for p,q in ks))
    mm=[m for m in modes if m[0]+m[1]!=0]
    A=np.array(cols).T
    r=linprog(-np.array(c),A_ub=np.vstack([A,-A]),b_ub=np.r_[np.ones(len(X)),50*np.ones(len(X))],bounds=[(-50,50)]*len(c),method='highs')
    return -r.fun,[(m,round(v,4)) for m,v in zip(mm,r.x) if abs(v)>1e-5]
if __name__=="__main__":
    for K in (1,2,3,4,5):
        for a in (.5,.6,.7,.8,.9): 
            v,s=run(K,a); print(K,a,round(v,4),s if K<4 else len(s),flush=True)
