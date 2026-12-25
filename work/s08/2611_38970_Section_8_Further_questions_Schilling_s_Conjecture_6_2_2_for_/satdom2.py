# core maps c:S->subsets of size<=s with union over every minimal cover = [7]; strict if some maximal noncover becomes cover,
# or some |c(D)|<=s-1 (free element randomised), or two distinct D1,D2 with a common image (support shrinks)
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
from satdom import analyse, name
b=int(sys.argv[1]); s=7-b
def reduce_map(S,b=b):
    s=7-b; n=len(S); mc,mn=analyse(S); X=lambda d,i:7*d+i+1; top=7*n; cl=[]
    for d in range(n):
        ce=CardEnc.atmost([X(d,i) for i in range(7)],s,top_id=top); top=max(top,ce.nv); cl+=ce.clauses
    for t in mc:
        for i in range(7): cl.append([X(d,i) for d in range(n) if t>>d&1])
    with Cadical153(bootstrap_with=cl) as so:
        sel=[]
        for t in mn:
            top+=1; sel.append(top)
            for i in range(7): so.add_clause([-top]+[X(d,i) for d in range(n) if t>>d&1])
        for d in range(n):
            top+=1; sel.append(top); g=top
            ce=CardEnc.atmost([X(d,i) for i in range(7)],s-1,top_id=top); top=max(top,ce.nv)
            for c in ce.clauses: so.add_clause([-g]+c)
        for d,e in itertools.combinations(range(n),2):
            top+=1; sel.append(top)
            for i in range(7): so.add_clause([-top,-X(d,i),X(e,i)]); so.add_clause([-top,X(d,i),-X(e,i)])
        so.add_clause(sel)
        if so.solve():
            m=set(x for x in so.get_model() if x>0)
            return [sum(1<<i for i in range(7) if X(d,i) in m) for d in range(n)]
    return None
if __name__=="__main__":
    left=[]
    for l in open(f"{sys.path[0]}/left_b{b}.txt"):
        S=list(map(int,l.split()))
        if reduce_map(S) is None: left.append(S)
    from collections import Counter
    print(b,len(left),Counter(map(len,left)))
    for S in left: print([name(D) for D in S])
    open(f"{sys.path[0]}/left2_b{b}.txt","w").write("\n".join(" ".join(map(str,S)) for S in left))
