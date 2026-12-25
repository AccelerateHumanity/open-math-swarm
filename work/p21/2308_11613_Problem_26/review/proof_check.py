# Independent check: maximum edges of (star + vertex-disjoint matching) in bipartite graphs, sides a=m-1.
# DP over edges subsets avoided: for each centre c, ILP with x_e (star or matching edge), solved exactly.
import random
from ortools.sat.python import cp_model
def best(V,E,forced=True):
    b=0
    for c in V:
        M=cp_model.CpModel(); s={};t={}
        for e in E:
            t[e]=M.NewBoolVar('')
            if c in e: s[e]=M.NewBoolVar('')
        inS={v:M.NewBoolVar('') for v in V}
        M.Add(inS[c]==1)
        for e in s:
            v=e[0] if e[1]==c else e[1]
            M.Add(inS[v]==s[e])
        for v in V:
            if v!=c and not any(v in e for e in s): M.Add(inS[v]==0)
            M.Add(sum(t[e] for e in E if v in e)+inS[v]<=1)
        M.Maximize(sum(s.values())+sum(t.values()))
        S=cp_model.CpSolver(); S.parameters.num_workers=1
        assert S.Solve(M)==cp_model.OPTIMAL
        b=max(b,round(S.ObjectiveValue()))
    return b
random.seed(7)
for m in range(5,1000): assert (m-1)**2>=m*(m+1)//2
assert 3**2<4*5//2
for m in range(5,11):
    a=m-1; K=[(i,a+j) for i in range(a) for j in range(a)]
    r=[best(range(2*a),random.sample(K,m*(m+1)//2)) for _ in range(4)]
    print(m,"max pieces",r); assert max(r)<m
for m in (8,49):
    a=round((m*(m+1)//2)**.5); print("K_aa",m,a,a*a==m*(m+1)//2)
p=3;V=range(15);E=[(i,j) for i in V for j in V if i<j and (i//5!=j//5 or i%5==0 and j%5==1)]
print("n=15",len(E),best(V,E))
