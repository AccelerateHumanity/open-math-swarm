"""Independent check (SAT) for the PROOF review of arXiv:2511.22127, conjecture after Thm 8.1.
Lattices: down-set lattices of all posets with <=4 points (all distributive lattices with at most
4 join-irreducibles, sizes 2..16), plus M3 and N5.  imp is unknown; only SH2-SH4 are imposed.
Per lattice: (AT1 + violated identity), (AT1 alone), (violated identity alone)."""
from itertools import product, combinations
from pysat.solvers import Cadical153, Glucose4

def posets(k):
    pairs=[(i,j) for i in range(k) for j in range(i+1,k)]   # natural labelling suffices
    for bits in product((0,1),repeat=len(pairs)):
        r={p for p,b in zip(pairs,bits) if b}
        if all((i,l) in r for (i,j) in r for (j2,l) in r if j==j2): yield r
def downsets(k,r):
    return [s for s in range(1<<k) if all(not(s>>j&1) or s>>i&1 for i,j in r)]
def lattices():
    seen=set()
    from itertools import permutations
    for k in range(1,5):
        for r in posets(k):
            key=(k,min(tuple(sorted((p[i],p[j]) for i,j in r)) for p in permutations(range(k))))
            if key in seen: continue
            seen.add(key)
            D=downsets(k,r); ix={d:i for i,d in enumerate(D)}
            yield f"J={k} {sorted(r)}",[[ix[a&b] for b in D] for a in D],ix[0],ix[(1<<k)-1]
    yield "M3",[[a if a==b else (b if a==4 else a if b==4 else 0) for b in range(5)] for a in range(5)],0,4
    le={(a,a) for a in range(5)}|{(0,a) for a in range(5)}|{(a,4) for a in range(5)}|{(1,2)}
    m=lambda a,b: max((c for c in range(5) if (c,a) in le and (c,b) in le),key=lambda c:sum((d,c) in le for d in range(5)))
    yield "N5",[[m(a,b) for b in range(5)] for a in range(5)],0,4

def clauses(M,bot,top):
    n=len(M);R=range(n);X=lambda a,b,v:1+a*n*n+b*n+v
    C=[]
    for a in R:
        C.append([X(a,a,top)])
        for b in R:
            C.append([X(a,b,v) for v in R]); C+= [[-X(a,b,v),-X(a,b,w)] for v,w in combinations(R,2)]
            C+= [[-X(a,b,v)] for v in R if M[a][v]!=M[a][b]]
    for x,y,z in product(R,R,R):
        p,q=M[x][y],M[x][z]
        C+= [[-X(y,z,v),-X(p,q,w)] for v in R for w in R if M[x][v]!=M[x][w]]
    AT=[[-X(x,bot,s),-X(s,x,t),X(t,bot,top)] for x in R for s in R for t in R]
    V=[];base=n**3+1;sel=[]
    for x,y in combinations(R,2):
        s=base+len(sel);sel.append(s)
        V+= [[-s,-X(x,bot,p),-X(y,bot,q),-X(p,q,v),-X(q,p,v)] for p in R for q in R for v in R]
    V.append(sel)
    return n,C,AT,V
def sat(*cs):
    with Cadical153(bootstrap_with=sum(cs,[])) as s: return s.solve()
def count(n,cs):
    with Glucose4(bootstrap_with=cs) as s:
        c=0
        while s.solve():
            m=[l for l in s.get_model()[:n**3] if l>0]; c+=1; s.add_clause([-l for l in m])
        return c
bad=0;N=0
for name,M,b,t in lattices():
    n,C,AT,V=clauses(M,b,t);N+=1
    r=(sat(C,AT,V),sat(C,AT),sat(C,V));bad+=r[0]
    extra=(" ops=%d AT1ops=%d"%(count(n,C),count(n,C+AT))) if n<=4 else ""
    print(f"n={n:2d} {name}: AT1&violation={r[0]} AT1={r[1]} violation_without_AT1={r[2]}{extra}",flush=True)
print("lattices",N,"counterexamples",bad)
