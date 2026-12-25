# box in Z^k x Z/m ; last coord mod m
import itertools,sys
from pysat.solvers import Cadical153,Glucose4
def build(N,free,mods,hyp,notB=(),zero=True):
    P=list(itertools.product(*([range(-N,N+1)]*free+[range(m) for m in mods]))); V={p:i+1 for i,p in enumerate(P)}
    red=lambda p:tuple(p[:free])+tuple(t%m for t,m in zip(p[free:],mods))
    neg=lambda p:red(tuple(-t for t in p)); add=lambda p,q:red(tuple(s+t for s,t in zip(p,q)))
    cl=[]
    for x in P:
        for y in P:
            s=add(x,y);d=add(x,neg(y))
            if s in V and d in V: cl.append([-V[x],-V[y],V[s],V[d]])
    if zero: cl.append([V[red((0,)*(free+len(mods)))]])
    cl+=[[V[red(p)] if s else -V[red(p)]] for p,s in hyp]
    cl+=[[-V[red(p)],-V[neg(p)]] for p in notB]
    return P,V,cl
def run(name,N,free,mods,hyp,notB=(),core=True,show=30):
    P,V,cl=build(N,free,mods,hyp,notB)
    g=Cadical153(bootstrap_with=cl)
    if g.solve():
        mo=g.get_model();miss=[p for p in P if mo[V[p]-1]<0];miss.sort(key=lambda p:sum(map(abs,p[:free])))
        print(name,N,mods,'SAT missing',len(miss),miss[:show]);return False
    print(name,N,mods,'UNSAT')
    if core:
        inv={v:p for p,v in V.items()};n=len(P)
        def test(idx):
            g=Glucose4()
            for k,i in enumerate(idx): g.add_clause(cl[i]+[-(n+1+k)])
            return None if g.solve(assumptions=[n+1+k for k in range(len(idx))]) else [idx[a-n-1] for a in g.get_core()]
        keep=test(list(range(len(cl))))
        for i in list(keep):
            if i in keep:
                t=test([k for k in keep if k!=i])
                if t is not None: keep=t
        for i in keep: print('   ',' v '.join(('+' if l>0 else '-')+str(inv[abs(l)]) for l in cl[i]))
    return True
A=lambda *p:[(p,1),(tuple(-t for t in p),0)]
B=lambda *p:[(p,1),(tuple(-t for t in p),1)]
