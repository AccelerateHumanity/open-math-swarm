# SAT search: k-diregular orientation, |N2+(v)|=k all v, but |N2-(0)|>=k+1  (Conjecture 8.2 of 2603.29626)
import sys, itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
k=int(sys.argv[1]); n=int(sys.argv[2])
pool=IDPool(); cnf=CNF()
A=lambda u,v: pool.id(('a',u,v))
Y=lambda v,w: pool.id(('y',v,w))
P=lambda v,w: pool.id(('p',v,w))
V=range(n)
for u in V:
    for v in V:
        if u<v: cnf.append([-A(u,v),-A(v,u)])
def card(lits,b,kind):
    f={'eq':CardEnc.equals,'le':CardEnc.atmost,'ge':CardEnc.atleast}[kind](lits=lits,bound=b,vpool=pool,encoding=EncType.seqcounter)
    cnf.extend(f.clauses)
for v in V:
    card([A(v,w) for w in V if w!=v],k,'eq'); card([A(w,v) for w in V if w!=v],k,'eq')
for v in V:
    for w in V:
        if v==w: continue
        ts=[]
        for u in V:
            if u in (v,w): continue
            t=pool.id(('t',v,u,w)); ts.append(t)
            cnf.append([-t,A(v,u)]); cnf.append([-t,A(u,w)]); cnf.append([t,-A(v,u),-A(u,w)])
            cnf.append([P(v,w),-t])
        cnf.append([-P(v,w)]+ts)
        # y = p and not a
        cnf.append([-Y(v,w),P(v,w)]); cnf.append([-Y(v,w),-A(v,w)]); cnf.append([Y(v,w),-P(v,w),A(v,w)])
for v in V: card([Y(v,w) for w in V if w!=v],k,'eq')
card([Y(w,0) for w in V if w!=0],k+1,'ge')
# symmetry: out-neighbours of 0 are 1..k
for w in range(1,k+1): cnf.append([A(0,w)])
t=time.time()
with Cadical153(bootstrap_with=cnf.clauses) as s:
    r=s.solve()
    print("k",k,"n",n,"SAT" if r else "UNSAT",round(time.time()-t,1),flush=True)
    if r:
        m=set(x for x in s.get_model() if x>0)
        print([(u,v) for u in V for v in V if u!=v and A(u,v) in m])
