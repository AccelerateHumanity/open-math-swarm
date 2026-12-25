# exact: directed edge-disjoint routing as SAT (unit flows, arc capacity 1); decoded and re-verified
import sys,time
from itertools import permutations
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def solve(s):
    N=len(s);n=N.bit_length()-1;X=lambda v,a,k:v*N*n+a*n+k+1
    top=N*N*n;S=Cadical153()
    for a in range(N):
        for k in range(n):
            L=[X(v,a,k) for v in range(N) if s[v]!=v]
            c=CardEnc.atmost(L,1,top_id=top,encoding=EncType.seqcounter);top=max(top,c.nv)
            for q in c.clauses:S.add_clause(q)
    for v in range(N):
        if s[v]==v:continue
        for a in range(N):
            O=[X(v,a,k) for k in range(n)];I=[X(v,a^(1<<k),k) for k in range(n)]
            for L in(O,I):
                for i in range(n):
                    for j in range(i):S.add_clause([-L[i],-L[j]])
            if a==v:S.add_clause(O);[S.add_clause([-x]) for x in I]
            elif a==s[v]:S.add_clause(I);[S.add_clause([-x]) for x in O]
            else:
                for x in O:S.add_clause([-x]+I)
                for x in I:S.add_clause([-x]+O)
    if not S.solve():return None
    M=set(x for x in S.get_model() if x>0);S.delete();used=set();P=[]
    for v in range(N):
        a=v;p=[v]
        while a!=s[v]:
            k=[k for k in range(n) if X(v,a,k) in M][0];assert (a,k) not in used;used.add((a,k));a^=1<<k;p.append(a)
        assert len(set(p))==len(p);P.append(p)
    return P
def canon(s):
    N=len(s);n=N.bit_length()-1;best=None
    for p in permutations(range(n)):
        m=[sum(1<<p[k] for k in range(n) if a>>k&1) for a in range(N)]
        for t in [x for x in range(N) if s[x]!=N-1-x]:
            r=[0]*N
            for a in range(N): r[m[a^t]]=m[s[a]^t]
            r=tuple(r)
            if best is None or r<best:best=r
    return best
if __name__=="__main__":
    A={canon(tuple(map(int,l.split()))) for l in open(sys.argv[1])}
    print("classes",len(A),flush=True);w=open(sys.argv[2],"w")
    for i,s in enumerate(sorted(A)):
        t=time.time();P=solve(s);print(i,"SAT" if P else "UNSAT "+str(s),round(time.time()-t,1),flush=True)
        if P:w.write(repr((s,P))+"\n");w.flush()
    print("DONE")
