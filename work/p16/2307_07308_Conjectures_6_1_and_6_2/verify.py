"""Numerical check of the counterexample d=6t, n=15t (t=1..4)."""
import itertools, numpy as np
def ac(A): return np.linalg.eigvalsh(np.diag(A.sum(0))-A)[1]
def girth_small(A):
    if np.trace(A@A@A): return 3
    B=A@A; np.fill_diagonal(B,0)
    return 4 if (B>1).any() else 5
P=list(itertools.combinations(range(6),2))
W=np.array([[int(not set(p)&set(q)) for q in P] for p in P])
C5=np.array([[int((i-j)%5 in(1,4)) for j in range(5)] for i in range(5)])
for t in range(1,5):
    J=np.ones((t,t),int); G=np.kron(W,J); H=np.kron(C5,np.ones((3*t,3*t),int))
    for X in(G,H): assert X.shape==(15*t,)*2 and (X.sum(0)==6*t).all()
    print(t,"girths",girth_small(G),girth_small(H),"AC",ac(G),ac(H),"expected",5*t,(15-3*5**.5)/2*t)
