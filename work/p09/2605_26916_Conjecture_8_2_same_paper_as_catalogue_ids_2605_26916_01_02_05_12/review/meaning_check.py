"""Independent check of the Lean reading of Conjecture 8.2 (arXiv:2605.26916).
Builds P_tau from the inequalities literally (ideals = down-closed sets), computes the Moebius
function by recursion, the M-triangle, and its transmutation by exact polynomial division; compares
with the two matrices printed in Example 8.3; then tests the duality for all preorders of size <= 3
(size 0 included) and for the running example."""
from itertools import product, combinations
import sympy as sp
x,y=sp.symbols('x y')
def points(n,le):
    ids=[I for k in range(n+1) for I in combinations(range(n),k)
         if all(a in I for b in I for a in range(n) if le[a][b])]
    return [p for p in product(range(n+1),repeat=n) if all(sum(p[i] for i in I)<=len(I) for I in ids)]
def mtri(P):
    P=sorted(P,key=sum); M={}
    leq=lambda a,b: all(s<=t for s,t in zip(a,b))
    for i,a in enumerate(P):
        mu={a:1}
        for b in P[i+1:]:
            if leq(a,b): mu[b]=-sum(v for c,v in mu.items() if leq(c,b))
        for b,v in mu.items():
            if v: M[sum(a),sum(b)]=M.get((sum(a),sum(b)),0)+v
    return {k:v for k,v in M.items() if v}
def trans(M):
    # sum m_ij (1-y)^i (1-xy)^(j-i), j>=i, hence a polynomial
    e=sum(v*(1-y)**i*(1-x*y)**(j-i) for (i,j),v in M.items())
    return {k:int(v) for k,v in sp.Poly(sp.expand(e),x,y).terms() if v}
def dual(T,n): return all(T.get((n-i,n-j),0)==T.get((j,i),0) for i in range(n+1) for j in range(n+1)) and all(i<=n and j<=n for i,j in T)
def show(M,n):
    for j in range(n,-1,-1): print(' '.join('%5d'%M.get((i,j),0) for i in range(n+1)))
def clos(n,rel):
    le=[[i==j or (i,j) in rel for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): le[i][j]=le[i][j] or (le[i][k] and le[k][j])
    return le
# running example: a=0,b=1,c=2,d=3,e=4 ; a~c < e, b < d, b < e
le=clos(5,{(0,2),(2,0),(0,4),(1,3),(1,4)})
P=points(5,le); print(len(P),'points,',sum(sum(p)==5 for p in P),'of rank 5')
M=mtri(P); show(M,5); T=trans(M); print(); show(T,5); print('dual:',dual(T,5))
for n in range(4):
    c=bad=0
    prs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for m in range(2**len(prs)):
        rel={p for t,p in enumerate(prs) if m>>t&1}; le=clos(n,rel)
        if {(i,j) for i,j in prs if le[i][j]}!=rel: continue
        c+=1; bad+=not dual(trans(mtri(points(n,le))),n)
    print('n =',n,'preorders',c,'failures',bad)
