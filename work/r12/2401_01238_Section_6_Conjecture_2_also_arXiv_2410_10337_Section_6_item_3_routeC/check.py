# numerical sanity check: random graphs with half the vertices of degree 2, half of degree 3
# (pairing model: loops, multi-edges and half-loops allowed); prints the smallest rho found.
import numpy as np, random
random.seed(1)
best=9
for _ in range(20000):
    n=random.choice([1,2,3,4,5]); t=[v for v in range(n) for _ in range(2)]+[n+v for v in range(n) for _ in range(3)]
    m=5*n; d=list(range(m)); random.shuffle(d); inv=[0]*m
    k=random.choice([j for j in range(0,min(m,4)+1) if (m-j)%2==0])
    for i in d[:k]: inv[i]=i          # half-loops
    for i in range(k,m,2): inv[d[i]]=d[i+1]; inv[d[i+1]]=d[i]
    B=np.array([[float(t[inv[f]]==t[e] and e!=inv[f]) for e in range(m)] for f in range(m)])
    best=min(best,max(abs(np.linalg.eigvals(B))))
print(best, max(np.roots([1,0,-1,-2]).real))
