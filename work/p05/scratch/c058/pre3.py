# six parts dividing c, product c^3, sum = sum of c/part, not self-dual
from itertools import combinations_with_replacement as cwr, combinations
from math import prod
def pre(l,k): return sorted(prod(s) for s in combinations(l,k))
found=0
for c in range(2,400):
    D=[d for d in range(1,c+1) if c%d==0]
    if len(D)>18: continue
    T={}
    for t in cwr(D,3):
        T.setdefault((prod(t),sum(t)-sum(c//x for x in t)),[]).append(t)
    seen=set()
    for (p,s),L in T.items():
        if c**3%p: continue
        for u in T.get((c**3//p,-s),[]):
            for t in L:
                A=tuple(sorted(t+u)); B=tuple(sorted(c//x for x in A))
                if A<B and A not in seen:
                    seen.add(A); assert pre(A,3)==pre(B,3) and sum(A)==sum(B)
                    print(c,A,B,sum(A)); found+=1
    if found>8: break
