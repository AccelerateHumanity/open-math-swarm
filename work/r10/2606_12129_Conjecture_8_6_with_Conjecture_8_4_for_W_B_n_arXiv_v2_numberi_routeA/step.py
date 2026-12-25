import sys
from core import *
from pysat.solvers import Cadical153, Glucose4
def data(n,k,v):
    ww=list(v)+[-a for a in reversed(v)]
    return tuple(a for a in ww if 0<a<=k), tuple(a for a in v if abs(a)>k)
def smallorder(n,k,v):
    # W_J part a and quotient part b, via values
    return data(n,k,v)
def violating(n,k,v,w):
    a,b=data(n,k,v); c,d=data(n,k,w)
    # t in W_J iff quotient pattern equal
    f=lambda v:tuple(0 if abs(x)>k else (1 if x>0 else -1) for x in v)
    return f(v)!=f(w) and (a,b)!=(c,d)
if __name__=='__main__':
    n=int(sys.argv[1]); M=Model(n)
    for k in range(1,n+1):
        V=[e for e in M.var if violating(n,k,*e)]
        g=[e for e in V if e[0][0]==e[1][0]]; r=[e for e in V if e[0][0]!=e[1][0]]
        S=Glucose4(bootstrap_with=M.cl+[[-M.var[e]] for e in g])
        ok,lits=S.propagate(); L=set(lits)
        # weak edges violating? would be contradiction
        print('k',k,'violating p>1',len(g),'p=1',len(r),'consistent',ok,'killed by UP',sum(-M.var[e] in L for e in r),'killed by one-step',sum(not S.propagate(assumptions=[M.var[e]])[0] for e in r),'killed by SAT',sum(not S.solve(assumptions=[M.var[e]]) for e in r))
        surv=[e for e in r if S.propagate(assumptions=[M.var[e]])[0]]
        print('   survivors',surv[:12])
