import itertools,sys
from pysat.solvers import Cadical153, Glucose4
def solve(N,dim,hyp,use2=True,zero=True,core=False,extra=lambda P,V:[]):
    P=list(itertools.product(range(-N,N+1),repeat=dim)); V={p:i+1 for i,p in enumerate(P)}
    neg=lambda p:tuple(-t for t in p)
    add=lambda p,q:tuple(s+t for s,t in zip(p,q)); 
    cl=[]
    for x in P:
        for y in P:
            s=add(x,y); d=add(x,neg(y))
            if s in V and d in V: cl.append([-V[x],-V[y],V[s],V[d]])
        if use2:
            t=add(x,x)
            if t in V: cl.append([-V[x],V[neg(x)],-V[t],V[neg(t)]])
    if zero: cl.append([V[neg(neg((0,)*dim))]])
    cl+=[[V[p] if s else -V[p]] for p,s in hyp]
    cl+=extra(P,V)
    if not core:
        g=Cadical153(bootstrap_with=cl); r=g.solve(); return r,[p for p in P if g.get_model()[V[p]-1]>0] if r else None
    g=Glucose4(); n=len(P)
    inv={v:p for p,v in V.items()}
    keep=list(range(len(cl)))
    def test(idx):
        g=Glucose4()
        for k,i in enumerate(idx): g.add_clause(cl[i]+[-(n+1+k)])
        r=g.solve(assumptions=[n+1+k for k in range(len(idx))])
        return None if r else [idx[-0+ (a-n-1)] for a in g.get_core()]
    keep=test(keep)
    if keep is None: return None
    for i in list(keep):
        if i in keep:
            t=test([k for k in keep if k!=i])
            if t is not None: keep=t
    return False,[[('+' if l>0 else '-')+str(inv[abs(l)]) for l in cl[i]] for i in keep]
if __name__=="__main__":
    A2=[((1,0),1),((-1,0),0),((0,1),1),((0,-1),0)]
    for name,h in [("a-b notin S",[((1,-1),0)]),("a+b in A",[((1,1),1),((-1,-1),0)]),("2a-b notin A: not in S",[((2,-1),0)]),("2a-b in B",[((2,-1),1),((-2,1),1)])]:
        for N in (3,4,5,6,8):
            r=solve(N,2,A2+h); print(name,N,r[0], r[1] if r[0] and N==8 else ''); 
            if not r[0]:
                c=solve(N,2,A2+h,core=True)[1]; print(len(c)); [print(x) for x in c]; break
