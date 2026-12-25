# Independent recomputation of the finite facts behind solution.lean
from itertools import product
from math import log
X=range(3); F={(0,1),(0,2),(1,0),(2,0)}
assert F=={(a,b) for a in X for b in X if (a==0)==(b!=0)} and F=={(b,a) for a,b in F}
assert all((a,a) not in F for a in X)          # no fixed point of the shift
def words(n):
    return [w for w in product(X,repeat=n) if all(p in F for p in zip(w,w[1:]))]
code=lambda w,M:(w[0]==0,)+tuple(w[2*i]==1 or w[2*i+1]==1 for i in range(M))
for n in range(1,15):
    W=words(n)
    assert len(W)==2**(n//2)+2**((n+1)//2)     # exact word count
    if n%2==0:
        M=n//2
        assert len(W)==2**(M+1)==len({code(w,M) for w in W})
    # cylinders of length n = nonempty members of the join, disjoint: cover number = len(W)
    if n>1: print(n,len(W),"log N/(n-1) =",round(log(len(W))/(n-1),4),"(log2)/2 =",round(log(2)/2,4))
# counting used in not_semi: 2^(m+4) <= 2*2^(m+2) false; indices i+j<2(m+2)
for m in range(200):
    assert 2**(m+4)>2*2**(m+2) and (m+3)+(m-1)<2*(m+2)
# lemma fin3
for a,b,c,d in product(X,repeat=4):
    if (a==0)==(c!=0) and (b==0)==(d!=0) and (a==0)==(b==0) and (a==1 or c==1)==(b==1 or d==1):
        assert a==b and c==d
# Finite analogue of (U): each u starting with 1/2 has one preimage, each u starting with 0 has two
for u in words(9):
    pre=[a for a in X if (a,u[0]) in F]
    assert len(pre)==(2 if u[0]==0 else 1)
    assert all((a==0)!=(u[0]==0) for a in pre)
# sigma^2: cylinders [01],[02] each map onto {x_0=0}, so sigma^2 is separated turbulent
W=words(8)
for a in (1,2):
    assert {w[2:] for w in W if w[:2]==(0,a)}=={w for w in words(6) if w[0]==0}
print("all checks passed")
