# Independent check: run the greedy on random graphs, random orders and random lists of size 2d(v)+1.
import random
random.seed(1)
def run(n,p,pal):
    A=[set() for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if random.random()<p: A[i].add(j);A[j].add(i)
    L=[random.sample(range(max(pal,2*len(a)+1)),2*len(a)+1) for a in A]
    order=random.sample(range(n),n); phi={}; first={}
    for v in order:
        bad={phi[u] for u in A[v] if u in phi}|{phi[first[u]] for u in A[v] if u in first}
        phi[v]=next(c for c in L[v] if c not in bad)   # StopIteration would refute the counting
        for u in A[v]: first.setdefault(u,v)
    for v in range(n):
        assert phi[v] in L[v] and all(phi[u]!=phi[v] for u in A[v])
        cs=[phi[u] for u in A[v]]
        assert not cs or any(cs.count(c)==1 for c in cs)
for t in range(20000): run(random.randint(1,14),random.random(),random.randint(1,30))
print("20000 instances ok")
