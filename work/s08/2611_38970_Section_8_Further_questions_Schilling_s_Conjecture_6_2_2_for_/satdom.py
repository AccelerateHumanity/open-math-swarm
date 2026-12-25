# supports with no strict cover-preserving map f:S->s-sets
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
b=int(sys.argv[1]); s=7-b
Sets=[sum(1<<i for i in c) for c in itertools.combinations(range(7),b)]
name=lambda D:"".join(str(i+1) for i in range(7) if D>>i&1)
def analyse(S):
    n=len(S); U=[0]*(1<<n)
    for t in range(1,1<<n):
        l=(t&-t).bit_length()-1; U[t]=U[t&(t-1)]|S[l]
    cov=[t for t in range(1<<n) if U[t]==127]; cs=set(cov)
    mincov=[t for t in cov if all((t^(1<<i)) not in cs for i in range(n) if t>>i&1)]
    maxnon=[t for t in range(1<<n) if t not in cs and all((t|(1<<i)) in cs for i in range(n) if not t>>i&1)]
    return mincov,maxnon
def strict_map(S):
    n=len(S); mc,mn=analyse(S); X=lambda d,i:7*d+i+1; top=7*n
    cl=[]
    for d in range(n):
        ce=CardEnc.atmost([X(d,i) for i in range(7)],s,top_id=top); top=max(top,ce.nv); cl+=ce.clauses
    for t in mc:
        for i in range(7): cl.append([X(d,i) for d in range(n) if t>>d&1])
    with Cadical153(bootstrap_with=cl) as so:
        sel=[]
        for t in mn:
            top+=1; sel.append(top)
            for i in range(7): so.add_clause([-top]+[X(d,i) for d in range(n) if t>>d&1])
        so.add_clause(sel)
        if so.solve():
            m=set(x for x in so.get_model() if x>0)
            return [sum(1<<i for i in range(7) if X(d,i) in m) for d in range(n)]
    return None
if __name__=="__main__":
    left=[]
    for m in map(int,open(f"{sys.path[0]}/rigid_b{b}.txt")):
        S=[127^Sets[i] for i in range(35) if m>>i&1]
        if strict_map(S) is None: left.append(S)
    from collections import Counter
    print(b,len(left),Counter(map(len,left)))
    for S in left: print([name(D) for D in S])
    open(f"{sys.path[0]}/left_b{b}.txt","w").write("\n".join(" ".join(map(str,S)) for S in left))
