"""Finite checks of the two combinatorial steps.
1. Sym(m)-invariant subgroups of F_2^m are {0},<1>,even,all; no symmetric subgroup of
   F_2^{m+1} projects (deleting any coordinate) onto the even subgroup when m>=3.
2. Orders: rotations and the reversal of three consecutive groups of blocks generate Sym(n)."""
from itertools import product, permutations
def span(vs,m):
    S={(0,)*m}
    for v in vs: S|={tuple((a+b)%2 for a,b in zip(s,v)) for s in S}
    return frozenset(S)
def sym(m):
    out=set(); orb=[[v for v in product((0,1),repeat=m) if sum(v)==k] for k in range(m+1)]
    for c in product((0,1),repeat=m+1): out.add(span([v for k in range(m+1) if c[k] for v in orb[k]],m))
    return out
for m in range(1,7): print(m,sorted(len(s) for s in sym(m)))
for m in range(3,6):
    even=span([v for v in product((0,1),repeat=m) if sum(v)==2],m)
    print(m,"lift of even exists:",any({x[:-1] for x in S}==even for S in sym(m+1)))
for n in range(2,8):
    start=tuple(range(n)); seen={start}; st=[start]
    while st:
        w=st.pop()
        for i in range(n+1):
            for j in range(i,n+1):
                u=w[j:]+w[i:j]+w[:i]
                if u not in seen: seen.add(u); st.append(u)
    f=1
    for i in range(2,n+1): f*=i
    print(n,len(seen)==f)
