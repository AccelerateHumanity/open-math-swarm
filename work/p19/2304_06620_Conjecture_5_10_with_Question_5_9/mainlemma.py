# Search for a counterexample to the Main Lemma: S in G with 0 in S, condition (C),
# Stab(S) trivial, and |S \ -S| >= 2.   (Main Lemma => Conjecture 5.10(ii).)
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
from sympy import primefactors
def run(dims):
    els=list(itertools.product(*[range(d) for d in dims])); idx={g:i+1 for i,g in enumerate(els)}
    N=len(els); add=lambda g,h:tuple((a+b)%d for a,b,d in zip(g,h,dims)); neg=lambda g:tuple((-a)%d for a,d in zip(g,dims))
    s=Cadical153(); top=N
    for x in els:
        for y in els:
            s.add_clause([-idx[x],-idx[y],idx[add(x,y)],idx[add(x,neg(y))]])
    s.add_clause([idx[els[0]]])
    z=[]
    for x in els:
        top+=1; zx=top; z.append(zx)
        s.add_clause([-zx,idx[x]]); s.add_clause([-zx,-idx[neg(x)]])
    cnf=CardEnc.atleast(lits=z,bound=2,top_id=top); top=max(top,cnf.nv)
    for c in cnf.clauses: s.add_clause(c)
    # aperiodic: for each element g of prime order, some x with x in S, x+g not in S
    for g in els[1:]:
        o=1;h=g
        while h!=els[0]: h=add(h,g);o+=1
        if len(primefactors(o))==1 and o in primefactors(o):
            lits=[]
            for x in els:
                top+=1; w=top; lits.append(w)
                s.add_clause([-w,idx[x]]); s.add_clause([-w,-idx[add(x,g)]])
            s.add_clause(lits)
    r=s.solve()
    if r:
        m=set(l for l in s.get_model() if l>0); S=[x for x in els if idx[x] in m]
        return S
    return None
specs=[]
for a in sys.argv[1:]:
    specs.append(tuple(int(t) for t in a.split('x')))
for d in specs:
    r=run(d); print(d, "COUNTEREXAMPLE" if r else "ok", r if r else "",flush=True)
