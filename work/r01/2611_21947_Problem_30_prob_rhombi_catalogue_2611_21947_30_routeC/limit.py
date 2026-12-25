# limit problem: vertices of T have first coordinate x_j; axes 2,3 of the orthoplex lie in ker x.
# minimise lam: |a_ji|<=c_j, sum c=1, delta_jk-p_j = sum_i a_ji z_ik, sum_i|z_ik|<=lam
import numpy as np, sys
from scipy.optimize import minimize
def solve(x,starts,rng):
    x=np.array(x,float); best=(9,None)
    # basis: E3 coordinates of tetra: v_j=(x_j, w_j) w_j arbitrary affinely indep
    W=np.array([[0,0],[1,0],[0,1],[0,0.]])
    for _ in range(50):
        V=np.c_[x,W]; M=np.c_[V,np.ones(4)]
        if abs(np.linalg.det(M))>.05: break
        W=rng.normal(size=(4,2))
    Mi=np.linalg.inv(M) # lambda(v)= [v,1] @ Mi
    G=Mi[:3]  # G[i,j]= d lambda_j / d coord i
    # vars: axes H: h1 (3), h2(2),h3(2); cp(3); lam; c=barys(4); z+ , z- (4x3)
    def un(q): return q[0:3],q[3:5],q[5:7],q[7:10],q[10],q[11:15],q[15:27].reshape(4,3),q[27:39].reshape(4,3)
    def Hm(q):
        h1,h2,h3=q[0:3],q[3:5],q[5:7]
        return np.array([h1,[0,*h2],[0,*h3]])
    def eq(q):
        *_,cp,l,c,zp,zm=un(q)
        return np.r_[(cp+(zp-zm)@Hm(q)-V).ravel(),c.sum()-1]
    def ine(q):
        *_,cp,l,c,zp,zm=un(q)
        A=Hm(q)@G
        return np.r_[(c-A).ravel(),(c+A).ravel(),l-(zp+zm).sum(1)]
    for s in range(starts):
        H=rng.normal(size=(3,3)); H[1:,0]=0
        A=H@G; H/=abs(A).max(0).sum(); cp=V.mean(0)
        Z=(V-cp)@np.linalg.inv(H)
        q=np.r_[H[0],H[1,1:],H[2,1:],cp,abs(Z).sum(1).max(),abs(H@G).max(0),np.maximum(Z,0).ravel(),np.maximum(-Z,0).ravel()]
        try: r=minimize(lambda q:q[10],q,jac=lambda q:np.eye(39)[10],constraints=[dict(type='eq',fun=eq),dict(type='ineq',fun=ine)],bounds=[(None,None)]*15+[(0,None)]*24,method='SLSQP',options=dict(maxiter=300,ftol=1e-10))
        except Exception: continue
        if abs(eq(r.x)).max()<1e-7 and ine(r.x).min()>-1e-7 and r.fun<best[0]: best=(r.fun,r.x)
    return best,(Hm(best[1])@G).T if best[1] is not None else None, best[1][15:27].reshape(4,3)-best[1][27:].reshape(4,3)
if __name__=="__main__":
    rng=np.random.default_rng(1); N=10
    for i in range(N+1):
        print(i/N,[ (round(solve([0,i/N,k/N,1],25,rng)[0][0],3) if i<=k and i+k<=N else 0) for k in range(N+1)],flush=True)
