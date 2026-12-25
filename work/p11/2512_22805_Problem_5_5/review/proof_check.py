"""Independent check of the inductive greedy proof (as in solution.lean).
All labelled graphs on n<=5 vertices, insertion order 0..n-1 (all labelled graphs cover all
orders), random lists of size 2d+1 from small palettes; the invariant is tested after every
insertion for EVERY vertex, coloured or not, and the choice at each step is random."""
import random, itertools
random.seed(7)
def invariant(n,N,L,phi,c,S):
    for v in S:
        assert phi[v] in L[v]
        for u in N[v]&S: assert phi[u]!=phi[v]
    for v in range(n):
        T=N[v]&S
        if T:
            assert c[v] in T
            assert [phi[w] for w in T].count(phi[c[v]])==1
def run(n,E,extra):
    N=[set() for _ in range(n)]
    for a,b in E: N[a].add(b);N[b].add(a)
    D=max(map(len,N))
    L=[set(random.sample(range(2*D+1+extra),2*len(N[v])+1)) for v in range(n)]
    phi=[0]*n; c=list(range(n)); S=set()
    for a in range(n):
        F={phi[u] for u in N[a]}|{phi[c[u]] for u in N[a]}
        assert len(F)<=2*len(N[a])
        x=random.choice(sorted(L[a]-F))
        had=[bool(N[v]&S) for v in range(n)]
        phi[a]=x; S.add(a)
        c=[c[v] if had[v] else a for v in range(n)]
        invariant(n,N,L,phi,c,S)
k=0
for n in range(1,6):
    P=list(itertools.combinations(range(n),2))
    for m in range(1<<len(P)):
        E=[p for i,p in enumerate(P) if m>>i&1]
        for ex in (0,1,3):
            for _ in range(5): run(n,E,ex); k+=1
for _ in range(5000):
    n=random.randint(6,16); p=random.random()
    run(n,[e for e in itertools.combinations(range(n),2) if random.random()<p],random.randint(0,4)); k+=1
print("runs without failure:",k)
