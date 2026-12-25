# Conjecture 5.8 in Z/e: C,R subsets, 0 in both, |C|=|R|=p; for c in C, r in R: (c+r in C and R) or (c-r in C and r-c in R)
# mode even: find C!=R and C!=-R with |C|=|R|. mode odd: |C|=|R| odd and (C!=R or R!=-C)
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def solve(e,mode,p=None):
    pool=IDPool();c=lambda x:pool.id(('c',x%e));r=lambda x:pool.id(('r',x%e))
    cl=[[c(0)],[r(0)]]
    for x in range(e):
        for y in range(e):
            a=pool.id(('a',x,y))  # option (i)
            cl+= [[-c(x),-r(y),a,c(x-y)],[-c(x),-r(y),a,r(y-x)],[-a,c(x+y)],[-a,r(x+y)]]
    # |C|=|R|=p
    lits=[]
    if p is None: ps=range(1,e+1)
    else: ps=[p]
    sel=[]
    for q in ps:
        if mode=='odd' and q%2==0: continue
        s=pool.id(('p',q));sel.append(s)
        for L in ([c(x) for x in range(e)],[r(x) for x in range(e)]):
            enc=CardEnc.equals(lits=L,bound=q,vpool=pool,encoding=EncType.seqcounter)
            cl+=[[-s]+k for k in enc.clauses]
    cl.append(sel)
    d1=[];d2=[]
    for x in range(e):
        t=pool.id(('d1',x));d1.append(t);cl+=[[-t,c(x),r(x)],[-t,-c(x),-r(x)]]
        t=pool.id(('d2',x));d2.append(t);cl+=[[-t,c(x),r(-x)],[-t,-c(x),-r(-x)]]
    if mode=="even": cl+=[d1,d2]
    elif mode=="d1": cl+=[d1]
    elif mode=="d2": cl+=[d2]
    else:
        z=pool.id('z'); cl+=[[-z]+d1,[z]+d2]
    S=Cadical153(bootstrap_with=cl)
    if S.solve():
        m=set(S.get_model());return sorted(x for x in range(e) if c(x) in m),sorted(x for x in range(e) if r(x) in m)
    return None
import sys
if sys.argv[1]=="test":
    for e in range(3,13): print(e,solve(e,"d1"),solve(e,"d2"))
    sys.exit()
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for e in range(lo,hi+1):
    print(e,"even/any:",solve(e,'even'),"odd:",solve(e,'odd'),flush=True)
