# Independent evaluation of the definitions in Swarm.Statement: chi_la by exhaustion on small graphs.
from itertools import permutations
def copies(m,n,E): return m*n,[(i*n+a,i*n+b) for i in range(m) for a,b in E]
def chi(N,E):
    best=None
    for p in permutations(range(1,len(E)+1)):
        s=[0]*N
        for l,(a,b) in zip(p,E): s[a]+=l; s[b]+=l
        if all(s[a]!=s[b] for a,b in E):
            c=len(set(s)); best=c if best is None else min(best,c)
    return best
C=lambda n:[(i,(i+1)%n) for i in range(n)]
K4=[(a,b) for a in range(4) for b in range(a)]
print("K2 (no labelling expected):",chi(2,[(0,1)]))
for name,n,E in [("C3",3,C(3)),("C4",4,C(4)),("C5",5,C(5)),("K4",4,K4),("K4-e",4,K4[1:])]: print(name,chi(n,E))
for m,name,n,E in [(2,"C3",3,C(3)),(3,"C3",3,C(3)),(2,"C4",4,C(4)),(2,"K4-e",4,K4[1:])]:
    c=chi(*copies(m,n,E)); print(f"{m}{name}: chi_la={c}, mn={m*n}, k={m*n-c}")
