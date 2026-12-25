# direct: tope graph distances -> Mag as rational function (sum of inverse of q^d matrix), via orbit reduction-free linear solve over Q(q)
import itertools,sympy as sp
q=sp.symbols('q')
def topes(V):
    d=len(V[0]);S=set()
    for x in itertools.product(range(-7,8),repeat=d):
        s=[sum(a*b for a,b in zip(v,x)) for v in V]
        if all(s): S.add(tuple(1 if t>0 else -1 for t in s))
    return sorted(S)
def mag(T):
    D=[[sum(a!=b for a,b in zip(s,t)) for t in T] for s in T]
    # equitable partition by distance profile
    prof=[tuple(sorted(r)) for r in D]; cl=sorted(set(prof)); idx=[cl.index(p) for p in prof]
    M=sp.zeros(len(cl),len(cl))
    for c in range(len(cl)):
        rows=[ [sum(q**D[i][j] for j in range(len(T)) if idx[j]==e) for e in range(len(cl))] for i in range(len(T)) if idx[i]==c]
        assert all(sp.expand(r[e]-rows[0][e])==0 for r in rows for e in range(len(cl)))
        for e in range(len(cl)): M[c,e]=rows[0][e]
    w=M.LUsolve(sp.ones(len(cl),1)); deg=[sorted(set(sum(d==1 for d in D[i]) for i in range(len(T)) if idx[i]==c)) for c in range(len(cl))]
    return len(T),deg,sp.factor(sp.together(sum(idx.count(c)*w[c] for c in range(len(cl)))))
G=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
print(mag(topes(G)))
print(mag(topes([v+(0,) for v in G]+[(0,0,0,1)])))
