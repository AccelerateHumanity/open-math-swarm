# Independent check of the negative answer to Question 7.6 of arXiv:2609.13361
from itertools import combinations as cb
par={'a':1,'c':1,'d':2,'b':3,'e':3,'h':3,'f':3}  # vectors in F2^2: rank 2, 7 elements, nullity 5
def ind(X): X=list(X); return len(X)<=2 and len({par[x] for x in X})==len(X)
def circ(X): return not ind(X) and all(ind(set(X)-{x}) for x in X)
C=[set('ade'),set('be'),set('cdh'),set('eh'),set('fh')]
print("circuits:",all(map(circ,C)))
img={}
for r in range(6):
    for S in cb(range(5),r):
        U=frozenset(x for x in par if sum(x in C[i] for i in S)==1)
        assert not S or not ind(U),(S,U)
        img.setdefault(U,[]).append([i+1 for i in S])
print("collisions:",[(sorted(k),v) for k,v in img.items() if len(v)>1])
print("connected: every pair in a circuit:",all(any(circ(Z) and x in Z and y in Z for n in (2,3) for Z in cb(par,n)) for x,y in cb(par,2)))
