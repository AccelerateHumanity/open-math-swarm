# Independent check of the U_{1,6} example, from the definitions in arXiv:2609.13361.
from itertools import combinations
E=range(1,7); indep=lambda X: len(X)<=1
dep=[frozenset(X) for r in range(7) for X in combinations(E,r) if not indep(X)]
circ={X for X in dep if not any(Y<X for Y in dep)}
C=[frozenset(x) for x in ((1,2),(1,3),(1,4),(2,5),(2,6))]
assert len(C)==len(set(C))==6-1 and set(C)<=circ
assert all(any({x,y}<=D for D in circ) for x,y in combinations(E,2))
def uu(S): return frozenset(e for e in E if sum(e in C[i] for i in S)==1)
subs=[S for r in range(6) for S in combinations(range(5),r)]
assert all(not indep(uu(S)) for S in subs if S)
col=[([i+1 for i in S],[i+1 for i in T],sorted(uu(S))) for S,T in combinations(subs,2) if uu(S)==uu(T)]
print("circuit system of connected U_{1,6}: ok; colliding pairs:",col)
assert not any(frozenset(c[2]) in circ for c in col); print("no collision value is a circuit")
