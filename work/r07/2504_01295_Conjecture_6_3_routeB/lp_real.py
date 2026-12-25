# relaxation at a critical W for real p: is E f <= 0 forced when h<s ?
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def run(t,p,sg,h,K=6,N=24):
    s=1/t;q=p-1; x=np.unique(np.round(np.r_[np.arange(-N,N+1)/N,-s,s,np.array([1,-1,s,-s,s*s])*.03],9)); n=len(x)
    I,J=np.triu_indices(n); X=x[I];Y=x[J]
    pos=lambda z:np.maximum(z,0)
    f=lambda z: pos(z)**p-t**q*pos(-z)**p if sg>0 else pos(-z)**p-t**q*pos(z)**p
    sym=lambda g,c: g(X)*(Y+c*X)+g(Y)*(X+c*Y)
    Aeq=[X+Y,sym(lambda z:pos(z)**q,h),sym(lambda z:pos(-z)**q,h),1+0*X]
    Aub=[sym(lambda z:z**k,s) for k in range(1,K+1)]
    r=linprog(-(f(X)+f(Y)),A_ub=np.array(Aub),b_ub=np.zeros(K),A_eq=np.array(Aeq),b_eq=[0,0,0,1],method='highs')
    if r.status!=0: return None,None
    return -r.fun,[(round(X[i],3),round(Y[i],3),round(r.x[i],4)) for i in np.nonzero(r.x>1e-7)[0]]
for t in(1.2,1.5,2,3.5):
  for p in(2,2.1,2.5,2.9,3,3.5,4.5,7.5):
    for sg in(1,-1):
      vals=[(run(t,p,sg,h)[0],round(h*t,2)) for h in np.array([-.5,0,.3,.6,.8,.9,.97,1,1.1])/t]
      print(t,p,sg,[(None if v is None else round(v,5),h) for v,h in vals])
