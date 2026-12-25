"""Search for 0/1 matrices P,Q (g x g), rows b_i and T_j, with |b_i & T_i| = 1, |b_i & T_j| in {0,2} (i != j),
and every |b_i| >= 2.  WLOG (trace count) b_i & T_i = {i}.  UNSAT = the matrix lemma holds for this g."""
import sys, itertools
from pysat.solvers import Cadical153
for g in range(2,int(sys.argv[1])+1):
    c=itertools.count(1); R=range(g)
    P=[[next(c) for _ in R] for _ in R]; Q=[[next(c) for _ in R] for _ in R]
    s=Cadical153()
    for i in R:
        s.add_clause([P[i][i]]); s.add_clause([Q[i][i]])
        s.add_clause([P[i][x] for x in R if x!=i])
        for x in R:
            if x!=i: s.add_clause([-P[i][x],-Q[i][x]])
        for j in R:
            if i==j: continue
            z=[]
            for x in R:
                v=next(c); z.append(v)
                s.add_clause([-v,P[i][x]]); s.add_clause([-v,Q[j][x]]); s.add_clause([v,-P[i][x],-Q[j][x]])
            for a in R: s.add_clause([-z[a]]+[z[b] for b in R if b!=a])
            for t in itertools.combinations(z,3): s.add_clause([-a for a in t])
    r=s.solve(); print(g,"SAT" if r else "UNSAT",flush=True)
    if r:
        m=set(s.get_model())
        for M in (P,Q): print("\n".join("".join("1" if M[i][x] in m else "0" for x in R) for i in R)); print()
        break
