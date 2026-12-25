import sys,numpy as np,cvxpy as cp,sympy as sp
from red import *
def solve(N,drop=(),keep=None,obj='margin',verbose=0,zero=()):
    keys={};
    def key(w): return min(canon(w),canon(w[::-1]),key=str)
    Xs={};eq={}
    marg=cp.Variable();cons=[]
    for nm,(l,M) in blocks.items():
        if nm in drop: continue
        k=len(l);X=cp.Variable((k,k),symmetric=True);Xs[nm]=X
        cons.append(X>>(marg*np.eye(k) if obj=='margin' else 0))
        for a in range(k):
            for d in range(k):
                if (nm,min(a,d),max(a,d)) in zero: cons.append(X[a,d]==0)
                for w,v in M[a][d].items():
                    eq.setdefault(key(w),[]).append(float(v.subs(n,N) if hasattr(v,'subs') else v)*X[a,d])
    t={}
    for w,v in target.items(): t[key(w)]=t.get(key(w),0)+float(sp.sympify(v).subs(n,N))
    for w in set(eq)|set(t): cons.append(sum(eq.get(w,[]))==t.get(w,0))
    if obj=='margin': cons.append(marg<=1);o=cp.Maximize(marg)
    elif obj=='trace': o=cp.Minimize(sum(cp.trace(X) for X in Xs.values()))
    pr=cp.Problem(o,cons);pr.solve(solver=cp.CLARABEL)
    return pr.status,pr.value,{k:X.value for k,X in Xs.items()}
if __name__=='__main__':
    np.set_printoptions(precision=4,suppress=True,linewidth=150)
    for N in [4,5,6,8,12,20,50,1000]:
        for drop in [(),('H0','H1')]:
            s,v,X=solve(N,drop);print(N,drop,s,v)
