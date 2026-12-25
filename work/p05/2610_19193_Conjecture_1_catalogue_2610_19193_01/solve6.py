from sympy import *
import sys
L=[[(0, 0, 3, 2), (3, 0, 1, 4), (0, 2, 6, 5), (6, 2, 3, 4), (6, 4, 9, 5), (9, 4, 1, 1), (0, 5, 9, 1)],
[(0, 0, 3, 2), (3, 0, 1, 4), (0, 2, 6, 5), (6, 2, 3, 4), (0, 5, 9, 1), (9, 5, 6, 4), (9, 4, 1, 1)]]
import re
for P in L:
    xs={0:Integer(0),1:Integer(1)}; ys=dict(xs)
    for r in P:
        for v in(r[0],r[2]): xs.setdefault(v,Symbol('x%d'%v,positive=True))
        for v in(r[1],r[3]): ys.setdefault(v,Symbol('y%d'%v,positive=True))
    U=[v for d in(xs,ys) for v in d.values() if v.free_symbols]
    eq=[7*(xs[r[2]]-xs[r[0]])*(ys[r[3]]-ys[r[1]])-1 for r in P]
    G=groebner(eq,*U,order='lex'); print(G.exprs)
    for s in solve(eq,U,dict=True):
        d=[(simplify((xs[r[2]]-xs[r[0]]).subs(s)),simplify((ys[r[3]]-ys[r[1]]).subs(s))) for r in P]
        if all(N(a)>0 and N(b)>0 for a,b in d): print(d,[(N(a,6),N(b,6)) for a,b in d])
