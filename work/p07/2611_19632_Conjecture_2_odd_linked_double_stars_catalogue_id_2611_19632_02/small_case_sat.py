"""CEGAR SAT test of r(S_{2p+1}(n,m)) <= N: search a 2-colouring of K_N without a monochromatic tree.
Usage: small_case_sat.py n m p N [seconds]. UNSAT means the upper bound N holds.
Symmetry breaking: vertex 0 has red degree >= blue degree, with red neighbours listed first; lex-ordered row 1 inside blocks."""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
n,m,p,N=map(int,sys.argv[1:5]); limit=float(sys.argv[5]) if len(sys.argv)>5 else 800
v={}; c=0
for i in range(N):
    for j in range(i+1,N):
        c+=1; v[i,j]=v[j,i]=c
P=2*p+1
def pathsfind(adj):
    """all-in-one search for a tree in colour graph adj (bitmasks); return edge list or None"""
    full=(1<<N)-1
    def leaves(a,b,used):
        A=[x for x in range(N) if adj[a]>>x&1 and not used>>x&1]
        B=[x for x in range(N) if adj[b]>>x&1 and not used>>x&1]
        if len(A)<n or len(B)<m or len(set(A)|set(B))<n+m: return None
        s=set(B); A.sort(key=lambda x:x in s); L=A[:n]; R=[x for x in B if x not in L][:m]
        return (L,R) if len(R)==m else None
    def rec(path,used):
        if len(path)==P:
            r=leaves(path[0],path[-1],used)
            if r: return [*zip(path,path[1:])]+[(path[0],x) for x in r[0]]+[(path[-1],x) for x in r[1]]
            return None
        rest=adj[path[-1]]&~used
        while rest:
            b=rest&-rest; rest^=b; r=rec(path+[b.bit_length()-1],used|b)
            if r: return r
    import random
    st=[x for x in range(N) if bin(adj[x]).count('1')>=n+1]; random.shuffle(st)
    for s in st:
        r=rec([s],1<<s)
        if r: return r
S=Cadical153(); top=c
row=[v[0,j] for j in range(1,N)]
for a,b in zip(row,row[1:]): S.add_clause([a,-b])
S.add_clause([row[(N-1+1)//2-1]])
t0=time.time(); it=0
import random
perms=[list(range(N))]
while True:
    if time.time()-t0>limit: print("TIMEOUT after",it,"rounds"); break
    if not S.solve(): print("UNSAT",n,m,p,N,"rounds",it,"time",round(time.time()-t0,1)); break
    M=set(x for x in S.get_model()[:c] if x>0)
    bad=False
    for col in (1,0):
        adj=[sum(1<<j for j in range(N) if j!=i and ((v[i,j] in M)==bool(col))) for i in range(N)]
        for _ in range(3):
            e=pathsfind(adj)
            if not e: break
            bad=True
            # add clause for both colours and random relabellings
            for k in range(60):
                q=list(range(N))
                if k: random.shuffle(q)
                cl=[v[q[a],q[b]] for a,b in e]
                S.add_clause([-x for x in cl]); S.add_clause(cl)
    it+=1
    if not bad:
        print("SAT: avoiding colouring found",n,m,p,N,"rounds",it); print(["".join('1' if i!=j and v[i,j] in M else '0' for j in range(N)) for i in range(N)]); break
