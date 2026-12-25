"""SAT search for an acyclic post-game from v (vertex 0), k colours, for which the histories S1,S2,S3
(visited colour sets on arrival at v) are each winning for Adam but pairwise not mergeable.
A colour occurring in some S_i has a vertex before v, so at most one vertex after v; other colours at most 2."""
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def solve(k,S,N,cap_seen=1):
    full=(1<<k)-1
    T=[full&~s for s in S]
    U=0
    for s in S: U|=s
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    e={(u,w):nv() for u in range(N) for w in range(u+1,N)}
    eve=[nv() for _ in range(N)]
    col=[[nv() for c in range(k+1)] for _ in range(N)]
    cl=[]
    for u in range(N):
        cl.append(col[u][:])
        for a,b in itertools.combinations(col[u],2): cl.append([-a,-b])
    cl.append([col[0][0]])
    for c in range(1,k+1):
        cap=cap_seen if U>>(c-1)&1 else 2
        for t in itertools.combinations(range(N),cap+1): cl.append([-col[u][c] for u in t])
    P=range(full+1)
    # negative: Adam wins single i  (A[i][u][p] : Adam wins at u, p visited including u)
    for i in range(len(S)):
        A=[[nv() for p in P] for u in range(N)]; B=[[nv() for p in P] for u in range(N)] # B before counting u
        for u in range(N):
            for p in P:
                for c in range(k+1):
                    q=p|(1<<(c-1)) if c else p
                    cl.append([-B[u][p],-col[u][c],A[u][q]])
                if p&T[i]==T[i]: cl.append([-A[u][p]]); continue
                for w in range(u+1,N): cl.append([-A[u][p],-eve[u],-e[u,w],B[w][p]])
                ch=[]
                for w in range(u+1,N):
                    x=nv(); cl.append([-x,e[u,w]]); cl.append([-x,B[w][p]]); ch.append(x)
                # Adam: a good successor, or no successor at all (sink)
                z=nv()
                for w in range(u+1,N): cl.append([-z,-e[u,w]])
                cl.append([-A[u][p],eve[u],z]+ch)
        cl.append([B[0][0]])
    for i,j in itertools.combinations(range(len(S)),2):
        A=[[nv() for p in P] for u in range(N)]; B=[[nv() for p in P] for u in range(N)]
        for u in range(N):
            for p in P:
                for c in range(k+1):
                    q=p|(1<<(c-1)) if c else p
                    cl.append([-B[u][p],-col[u][c],A[u][q]])
                if p&T[i]==T[i] or p&T[j]==T[j]: continue
                ch=[]
                for w in range(u+1,N):
                    x=nv(); cl.append([-x,e[u,w]]); cl.append([-x,B[w][p]]); ch.append(x)
                cl.append([-A[u][p]]+ch)   # needs some successor from which Eve wins (both owners)
                for w in range(u+1,N): cl.append([-A[u][p],eve[u],-e[u,w],B[w][p]])
        cl.append([B[0][0]])
    s=Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    m=set(x for x in s.get_model() if x>0)
    return [( 'E' if eve[u] in m else 'A',[c for c in range(k+1) if col[u][c] in m][0],[w for w in range(u+1,N) if e[u,w] in m]) for u in range(N)]
if __name__=="__main__":
    k=int(sys.argv[1]); Ns=list(map(int,sys.argv[2].split(',')))
    seen=set()
    for tr in itertools.combinations(range((1<<k)-1),3):
        if any(a&b==a or a&b==b for a,b in itertools.combinations(tr,2)): continue
        def perm(s,p): return sum(1<<p[c] for c in range(k) if s>>c&1)
        can=min(tuple(sorted(perm(s,p) for s in tr)) for p in itertools.permutations(range(k)))
        if can in seen: continue
        seen.add(can)
        for N in Ns:
            r=solve(k,can,N)
            print([''.join(str(c+1) for c in range(k) if s>>c&1) for s in can],N,r,flush=True)
            if r: break
