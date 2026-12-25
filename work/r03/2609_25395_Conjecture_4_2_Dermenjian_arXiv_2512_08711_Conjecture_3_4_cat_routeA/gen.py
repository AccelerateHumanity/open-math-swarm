"""random SAT solutions, enlarged to maximal 2-closed theta-free sets.  args: count seed weights"""
import sys,random,e8sat,io,contextlib
from pysat.solvers import Cadical153,Glucose4
from e8sat import R,idx,th,build
N=int(sys.argv[1]);random.seed(int(sys.argv[2]));W=[tuple(map(int,a)) for a in sys.argv[3:]]
T=[(x,y,tuple(a+b for a,b in zip(x,y))) for x in R for y in R if x<y]; T=[t for t in T if t[2] in idx]
s=Glucose4();k=120;s.add_clause([-idx[th]])
for x,y,z in T:s.add_clause([-idx[x],-idx[y],idx[z]])
with contextlib.redirect_stdout(sys.stderr):
    for w in W:k=build(s,k,w,R[:-1])
def cl(A):
    A=set(A)
    while 1:
        n={z for x,y,z in T if x in A and y in A}-A
        if not n:return A
        A|=n
for _ in range(N):
    s.set_phases([random.choice([1,-1])*(i) for i in range(1,k+1)])
    if not s.solve():print("UNSAT",file=sys.stderr);break
    m=s.get_model();A={x for x in R if m[idx[x]-1]>0}
    o=R[:-1];random.shuffle(o)
    for x in o:
        if x not in A:
            B=cl(A|{x})
            if th not in B:A=B
    s.add_clause([idx[x] for x in R[:-1] if x not in A])
    print(*["".join(map(str,x)) for x in R if x in A],flush=True)
