"""Checks for the proof: (1) the coefficients of L_{m,n} reproduce the paper's Table 2,
(2) L_G log-concave for small graphs, (3) every matrix M_S(a) has at most one positive eigenvalue."""
import itertools, sys
import numpy as np
from collections import Counter
def J_of_graph(nv, edges):
    """vectors (z_0,l_1..l_{nv-1}); vertex 0 is the sink; z_0=(|E|-(nv-1))-sum l"""
    reach={tuple([0]*nv)}
    for (u,v) in edges:
        new=set()
        for x in reach:
            for w in (u,v):
                y=list(x); y[w]+=1; new.add(tuple(y))
        reach=new
    P=set()
    for x in reach:
        if all(t>=1 for t in x[1:]):
            for l in itertools.product(*[range(t) for t in x[1:]]): P.add(l)
    d=len(edges)-(nv-1)
    return {(d-sum(l),)+l for l in P}, d
def coeffs(J,d):
    c=Counter(d-z[0] for z in J); return [c[k] for k in range(max(c)+1)]
def lc(s): return all(s[i]**2>=s[i-1]*s[i+1] for i in range(1,len(s)-1))
def K(m,n): return m+n,[(i,m+j) for i in range(m) for j in range(n)]
def C(J,S,a): return sum(all(z[v]>=a[v] if v in S else z[v]==a[v] for v in range(len(a))) for z in J)
def checkM(J,d,N):
    cnt=0
    for r in range(N):
        for S in itertools.combinations(range(1,N),r):
            for a in itertools.product(range(d+1),repeat=N):
                if sum(a)>d: continue
                e=lambda *js: tuple(a[v]+js.count(v) for v in range(N))
                M=np.zeros((N+1,N+1))
                M[0,0]=C(J,S,a)
                for i in range(N):
                    M[0,i+1]=M[i+1,0]=C(J,S,e(i))
                    for j in range(N): M[i+1,j+1]=C(J,S,e(i,j))
                w=np.linalg.eigvalsh(M); cnt+=1
                assert sum(w>1e-8)<=1,(S,a,w)
    return cnt
if __name__=="__main__":
    J,d=J_of_graph(*K(5,3)); print("L_5,3",coeffs(J,d))
    J,d=J_of_graph(*K(4,4)); print("L_4,4",coeffs(J,d))
    for m,n in [(2,2),(2,3),(3,2),(4,2)]:
        J,d=J_of_graph(*K(m,n)); assert lc(coeffs(J,d)); print(m,n,coeffs(J,d),"matrices",checkM(J,d,m+n) if m+n<6 else "-")
    pairs=list(itertools.combinations(range(4),2)); k=0
    for r in range(3,7):
        for E in itertools.combinations(pairs,r):
            J,d=J_of_graph(4,E)
            if J: assert lc(coeffs(J,d)); k+=checkM(J,d,4)
    pairs=list(itertools.combinations(range(5),2)); g=0
    for r in range(4,11):
        for E in itertools.combinations(pairs,r):
            J,d=J_of_graph(5,E)
            if J: g+=1; assert lc(coeffs(J,d))
    print("4-vertex graphs, matrices:",k,"; 5-vertex graphs log-concave:",g)
