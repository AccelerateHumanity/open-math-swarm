# Runs the recursive construction of the proof on random instances and checks the output.
import random
def arb(n):
    t=random.choice(['rand','path','star']); o=list(range(n)); random.shuffle(o)
    if t=='path': return {o[k]:o[k-1] for k in range(1,n)}
    if t=='star': return {o[k]:o[0] for k in range(1,n)}
    return {o[k]:o[random.randrange(k)] for k in range(1,n)}
def solve(S,A,K):
    # A[c]: parent map restricted to S; returns (root, {v:(parent,colour)}), colours in K
    r=random.choice(sorted(S)); T={r}; F={}; used=set(); go=True
    while go:
        go=False
        for c in K:
            for v,u in A[c].items():
                if v in S and v not in T and u in T and (u,c) not in used:
                    F[v]=(u,c); used.add((u,c)); T.add(v); go=True
    if T==S: return r,F
    col={c for _,c in F.values()}; U=[c for c in K if c not in col]; R=S-T
    assert len(U)>=len(R)
    for c in U: assert all(A[c].get(v) is None or A[c][v] in R for v in R)
    i=random.choice(U)
    r2,F2=solve(R,{c:{v:u for v,u in A[c].items() if v in R} for c in U if c!=i},[c for c in U if c!=i])
    x=r; G=dict(F)
    while x in T:           # climb colour i from r until T is left
        G[x]=(A[i][x],i); x=A[i][x]
    G.update(F2); return r2,G
random.seed(1); nt=0; rec=0
for _ in range(60000):
    n=random.randint(2,12); pool=[arb(n) for _ in range(random.randint(1,n))]
    A={c:random.choice(pool) for c in range(n-1)}
    r,F=solve(set(range(n)),A,list(range(n-1)))
    assert set(F)==set(range(n))-{r}
    assert all(A[c][v]==u for v,(u,c) in F.items())
    assert len(set(F.values()))==n-1
    for v in range(n):
        k=0
        while v!=r: v=F[v][0]; k+=1; assert k<n
    nt+=1
print("ok",nt)
