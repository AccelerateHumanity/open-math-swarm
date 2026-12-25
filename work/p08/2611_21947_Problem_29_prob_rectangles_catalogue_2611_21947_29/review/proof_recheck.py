"""Reviewer recheck (PROOF part), written independently of the author's scripts.
Exact: barycentric identities, equality set of W*G >= 2|v|^2, frame value.
Numeric: minimum of F over SO(3), plus direct LP check of the ratio for random frames."""
import itertools
import numpy as np, sympy as sp
from scipy.optimize import minimize, linprog
from scipy.spatial.transform import Rotation
V=sp.Matrix([[2,2,1],[0,-1,-1],[1,0,0],[0,0,0]])
q=sp.Matrix([[0,1,-1],[0,1,-2],[1,-2,2],[-1,0,1]]); d=[0,0,0,1]
print("lambda_j(V_k)=delta:", (q*V.T+sp.Matrix(4,4,lambda i,j:d[i]))==sp.eye(4))
print("sum V_j q_j^T = I:", V.T*q==sp.eye(3), " sum q_j=0:", [sum(q[:,k]) for k in range(3)])
# Equality cases. 81 patterns s_j in {0,+,-}: linear system + strict signs, exact.
x=sp.symbols('x y z'); v=sp.Matrix(x); lines={}; big=0
for s in itertools.product((0,1,-1),repeat=4):
    rows=[list(q[j,:]) for j in range(4) if s[j]==0]
    for sg in (1,-1):
        J=[j for j in range(4) if s[j]==sg]
        rows+= [list(V[J[0],:]-V[j,:]) for j in J[1:]]
    N=sp.Matrix(rows).nullspace() if rows else sp.eye(3).columnspace()
    if not N: continue
    if len(N)>1: big+=1; print("dim",len(N),"pattern",s); continue
    for t in (1,-1):
        w=t*N[0]; qs=[(q[j,:]*w)[0] for j in range(4)]; ps=[(V[j,:]*w)[0] for j in range(4)]
        if all(sp.sign(a)==b for a,b in zip(qs,s)) and \
           all(b==0 or p==(max(ps) if b>0 else min(ps)) for p,b in zip(ps,s)):
            assert (max(ps)-min(ps))*sum(map(abs,qs))==2*w.dot(w)
            w=w*sp.ilcm(*[a.q for a in w]); w=w/sp.igcd(*w); 
            if next(a for a in w if a)<0: w=-w
            lines[tuple(w)]=1
print("equality lines:",list(lines),"higher-dim patterns:",big)
for a,b in itertools.combinations(lines,2): print(a,b,"dot",sum(p*r for p,r in zip(a,b)))
def Fx(fr):
    return sum(sp.Rational((max(V*sp.Matrix(b))-min(V*sp.Matrix(b)))*sum(map(abs,q*sp.Matrix(b))),2*sum(c*c for c in b)) for b in fr)
print("F at (0,2,-3),(2,3,2),(13,-6,-4):",Fx([(0,2,-3),(2,3,2),(13,-6,-4)]))
Vn=np.array(V,float); qn=np.array(q,float)
def F(B): P=Vn@B.T; return ((P.max(0)-P.min(0))*np.abs(qn@B.T).sum(0)).sum()/2
def Fr(r): return F(Rotation.from_rotvec(r).as_matrix())
rng=np.random.default_rng(1)
best=min((minimize(Fr,rng.normal(size=3)*1.5,method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-13,maxiter=4000)).fun) for _ in range(400))
print("numeric min F:",best,"53/17 =",53/17)
W=rng.normal(size=(10**6,3)); P=W@Vn.T
print("min WG/(2|v|^2) on 1e6 samples:",((P.max(1)-P.min(1))*np.abs(W@qn.T).sum(1)/2/(W**2).sum(1)).min())
# Direct LP, not using F: P unknown (c,r), scaled outer box: T in {|b_i.(x-e)|<=R_i}, with R=l r.
# normalise: put s=1/l, R_i free; r=s*R bilinear, but R_i minimal = half width, so maximise s linear.
err=0
for _ in range(200):
    B=Rotation.random(random_state=rng).as_matrix(); P=Vn@B.T; R=(P.max(0)-P.min(0))/2
    A=[];bb=[]
    for sg in itertools.product((1,-1),repeat=3):
        corner=(np.array(sg)*R)@B
        for j in range(4): A.append(np.r_[-qn[j],-qn[j]@corner]); bb.append(d[j])
    o=linprog([0,0,0,-1],A_ub=A,b_ub=bb,bounds=[(None,None)]*3+[(0,None)])
    err=max(err,abs(1/o.x[3]-F(B)))
print("max |LP ratio - F| over 200 frames:",err)
