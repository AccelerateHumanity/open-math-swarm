import sys; sys.argv=['x','none','5']
exec(open('/home/user/open-math-swarm/work/p08/scratch/c007/t2.py').read())
# general n perfect simplex with cube: T subset Q, Q subset n T (centred): vars V=(n+1)xn in [-1,1], min max_j ||y_j||_1 n-scale
def ctrcube(n,starts):
    def g(x):
        V=x[:n*(n+1)].reshape(n+1,n); a=x[n*(n+1):-1].reshape(n+1,n); L=x[-1]
        B=np.hstack([np.ones((n+1,1)),V])
        if abs(np.linalg.det(B))<1e-9: return np.full(3*(n+1)*n+(n+1),-1e3)
        I=np.linalg.inv(B); c=I[0]; u=I[1:].T
        # lambda_j(x/L)>=0 on Q: c_j L >= |u_j|_1
        return np.r_[(a-u).ravel(),(a+u).ravel(),c*L-a.sum(1),np.zeros(1)]
    m=2*n*(n+1)+1; go=np.r_[np.zeros(m-1),1]; best=(99,None)
    for _ in range(starts):
        V=rng.uniform(-1,1,size=(n+1,n)); B=np.hstack([np.ones((n+1,1)),V]); I=np.linalg.inv(B); 
        x=np.r_[V.ravel(),np.abs(I[1:].T).ravel(),20.]
        try: o=minimize(lambda x:x[-1],x,jac=lambda x:go,bounds=[(-1,1)]*(n*(n+1))+[(0,None)]*(n*(n+1))+[(1,None)],constraints=[dict(type='ineq',fun=g,jac=lambda x:numjac(g,x))],method='SLSQP',options=dict(maxiter=400,ftol=1e-12))
        except Exception: continue
        if g(o.x).min()>-1e-7 and o.fun<best[0]-1e-9: best=(o.fun,o.x)
    print('cube n',n,best[0]); 
    if best[1] is not None: print(np.round(best[1][:n*(n+1)].reshape(n+1,n),4),flush=True)
for n,s in((2,20),(3,20),(4,40),(5,60)): ctrcube(n,s)
