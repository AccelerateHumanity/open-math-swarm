# all solutions in Z/n with 0,1 in S, -1 not in S ; print S and A
import sys
from pysat.solvers import Minisat22
def sols(n):
    v=lambda i:i%n+1
    s=Minisat22()
    for x in range(n):
        for y in range(n):
            s.add_clause([-v(x),-v(y),v(x+y),v(x-y)])
    s.add_clause([v(0)]);s.add_clause([v(1)]);s.add_clause([-v(-1)])
    out=[]
    while s.solve():
        m=s.get_model();S=[i for i in range(n) if m[i]>0];out.append(S)
        s.add_clause([-(i+1) if m[i]>0 else i+1 for i in range(n)])
    return out
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    for S in sols(n):
        st=set(S);A=[x for x in S if (-x)%n not in st]
        print(n,len(S),"C=",[x for x in range(n) if x not in st],"A=",A)
