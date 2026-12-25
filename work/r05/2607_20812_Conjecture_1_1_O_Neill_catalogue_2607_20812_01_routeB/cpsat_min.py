# Exact minimum of e(F) over |F| = M+s points of the symplectic space F_2^{2k}
# (= even subsets of [2k+1]); uses CP-SAT.  Symmetry breaking: the standard
# Lagrangian W = span(e_1..e_k) has maximum intersection with F among all Lagrangians.
import sys, itertools
from ortools.sat.python import cp_model
k=int(sys.argv[1]); smin=int(sys.argv[2]); smax=int(sys.argv[3]); tl=float(sys.argv[4]) if len(sys.argv)>4 else 600
n2=2*k; M=2**k; P=list(range(2**n2))
def om(x,y):
    a1,b1=x&(M-1),x>>k; a2,b2=y&(M-1),y>>k
    return (bin(a1&b2).count('1')+bin(b1&a2).count('1'))&1
# enumerate Lagrangians: all k-dim totally isotropic subspaces (as frozensets)
def lagrangians():
    res=set(); 
    def rec(basis,span):
        if len(basis)==k:
            res.add(frozenset(span)); return
        for v in P:
            if v in span: continue
            if all(om(v,b)==0 for b in basis):
                if basis and v<basis[-1]: continue
                rec(basis+[v], span|{x^v for x in span})
    rec([],{0})
    return res
L=lagrangians(); W0=frozenset(range(M))
assert W0 in L
print("k",k,"#Lagrangians",len(L),flush=True)
for s in range(smin,smax+1):
    N=M+s
    m=cp_model.CpModel()
    x=[m.NewBoolVar(f"x{p}") for p in P]
    m.Add(x[0]==1)
    m.Add(sum(x)==N)
    edges=[(u,v) for u in range(1,len(P)) for v in range(u+1,len(P)) if om(u,v)]
    y={}
    for (u,v) in edges:
        y[u,v]=m.NewBoolVar("")
        m.AddBoolOr([x[u].Not(),x[v].Not(),y[u,v]])
    wsum=sum(x[p] for p in W0)
    for Lg in L:
        if Lg!=W0: m.Add(wsum>=sum(x[p] for p in Lg))
    obj=sum(y.values())
    m.Minimize(obj)
    sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=1
    st=sol.Solve(m)
    print("s",s,"N",N,"status",sol.StatusName(st),"best",sol.ObjectiveValue(),"bound",sol.BestObjectiveBound(),"conj",s*M//2,flush=True)
