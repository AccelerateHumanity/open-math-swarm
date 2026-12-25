# Independent end-to-end run: C = simplex cut by random halfspaces (H-polytope). Computes as(C), Minkowski centre,
# contact data, the map P, a nearly diagonal subfamily S, and checks z+rho*T subset conv{A(0),A(x_j)} subset A(C) subset T.
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
def run(n,cuts,level,k,seed):
    r=np.random.default_rng(seed)
    G=np.vstack([-np.eye(n),np.ones((1,n)),r.random((cuts,n))])
    h=np.concatenate([np.zeros(n),[1.0],np.full(cuts,level)])
    X=[];H=[]
    for g in G:                       # X_j maximises -g over C
        q=linprog(g,A_ub=G,b_ub=h,bounds=(None,None),method="highs"); X.append(q.x);H.append(-q.fun)
    X=np.array(X);H=np.array(H)
    q=linprog(np.r_[1.0,np.zeros(n)],A_ub=-np.c_[h,G],b_ub=-H,bounds=(None,None),method="highs")
    s=q.x[0]; m=-q.x[1:]/(s+1); y=-q.ineqlin.marginals
    I=np.where(y>1e-10)[0]; hh=(h-G@m)[I]; lam=y[I]*hh
    f=lambda x:(G[I]@(x-m))/hh
    P=np.array([lam*(1-f(X[i])) for i in I])      # row = P(x_i)
    N=len(I); d=np.diag(P)
    e=[abs(lam.sum()-1),np.abs(lam@(G[I]/hh[:,None])).max(),np.abs((1-d/lam)+s).max(),
       max(0,-P.min()),np.abs(P.sum(1)-1).max(),max(0,(lam-1/(1+s)).max()),max(0,(P-lam*(1+s)).max())]
    a2=s/n; c=a2/2; eps=c/4            # alpha^2 replaced by its only use, s/n
    J=np.where(d>=c)[0]; assert len(J)>a2*n/2
    S=[]
    for j in J:
        if all(P[j,l]<=eps/k and P[l,j]<=eps/k for l in S): S.append(j)
        if len(S)==k: break
    if len(S)<k: print(n,cuts,"greedy found only",len(S)); return
    hyp=k<=eps*(1+s)                  # needed for 1/(1+s)<=eps/k
    q0=lam[S]; M=(P[np.ix_(S,S)]-q0).T
    b=np.full(k,1/(2*k)); pts=[b]+[b+c/8*v for v in np.linalg.inv(M).T]
    sl=min(min(p.min(),1-p.sum()) for p in pts)
    print(f"n={n} cuts={cuts} contacts={N} s={s:.2f} |J|={len(J)} (bound {a2*n/2:.1f}) k={k} (thm k<={a2*n**.5/8:.2f}) k<=eps(1+s):{hyp} identities err={max(e):.1e} slack={sl:.4f}",flush=True)
for a in [(60,10,.95,2,1),(100,20,.95,4,2),(150,30,.9,5,3),(200,30,.9,6,4),(200,60,.8,4,5),(420,10,.97,2,6)]: run(*a)
