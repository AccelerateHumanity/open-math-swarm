# is there a C6-free graph on n vertices with m edges? (for the Hilton averaging argument)
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def test(n,m,L=6):
    V={};idx=lambda a,b:V.setdefault((min(a,b),max(a,b)),len(V)+1)
    for a,b in itertools.combinations(range(n),2): idx(a,b)
    cls=[]
    for c in itertools.permutations(range(n),L):
        if c[0]!=min(c) or c[1]>c[-1]: continue
        cls.append([-idx(c[i],c[(i+1)%L]) for i in range(L)])
    card=CardEnc.atleast(list(range(1,len(V)+1)),bound=m,top_id=len(V),encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cls+card.clauses)
    # symmetry: vertex 0 has max degree is hard; skip
    r=s.solve(); return r
for n,m in [(11,24),(11,26),(11,27)]:
    print(n,m,test(n,m),flush=True)
