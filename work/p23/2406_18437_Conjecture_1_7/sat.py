# Independent check: is there an intersecting temperate family on [n] of size >= T?  (pysat, cardinality encodings)
import sys
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n=int(sys.argv[1]); T=int(sys.argv[2])
N=1<<n; pc=[bin(a).count('1') for a in range(N)]
v=lambda a: a  # var index a for set a (a>=1); empty set excluded (var not used)
cnf=CNF(); top=N
for a in range(1,N):
    for b in range(a+1,N):
        if a&b==0: cnf.append([-a,-b])
for a in range(1,N):
    subs=[s for s in range(1,N) if s&a==s and s!=a]
    if len(subs)>pc[a]:
        enc=CardEnc.atmost(lits=subs,bound=pc[a],top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv)
        for c in enc.clauses: cnf.append(c+[-a])
enc=CardEnc.atleast(lits=list(range(1,N)),bound=T,top_id=top,encoding=EncType.seqcounter)
for c in enc.clauses: cnf.append(c)
with Cadical153(bootstrap_with=cnf.clauses) as s:
    r=s.solve()
    print("n",n,"size>=",T,"SAT" if r else "UNSAT")
    if r:
        mdl=set(l for l in s.get_model() if l>0)
        print(sorted(a for a in range(1,N) if a in mdl))
