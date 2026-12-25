import sys
from itertools import product
def orbit(n,m):
    Q=list(product((0,1),(0,1),range(n),range(m)))
    le=lambda p,q: all(x<=y for x,y in zip(p,q))
    F=set()
    if n>=3: F.add((0,0,2,0))
    if m>=3: F.add((0,0,0,2))
    F|={(1,1,0,0),(1,0,1,0),(0,1,0,1)}
    yield F
    while 1:
        I={q for q in Q if not any(le(f,q) for f in F)}
        F={q for q in I if not any(q!=p and le(q,p) for p in I)}
        yield F
if __name__=="__main__":
    n,m=int(sys.argv[1]),int(sys.argv[2]); g=orbit(n,m)
    for t in range(n+m+3):
        F=next(g); print(t,' '.join(sorted("%d%d|%d,%d"%f for f in F)))
