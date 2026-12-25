# Direct check, independent of the Lean file: semistandard hook fillings in 4 variables, exact integers only.
import itertools
from collections import Counter
def hook(a,b,n=4):
    c=Counter()
    for r in itertools.combinations_with_replacement(range(n),a+1):
        for s in itertools.combinations(range(r[0]+1,n),b):
            c[tuple((r+s).count(i) for i in range(n))]+=1
    return c
def mul(f,g):
    h=Counter()
    for a,x in f.items():
        for b,y in g.items(): h[tuple(p+q for p,q in zip(a,b))]+=x*y
    return h
al,be=(2,1,0),(3,2,1)          # Frobenius notation of (3,3,3,3)
f=Counter()
for s in itertools.permutations(range(3)):
    fix=sum(s[i]==i for i in range(3))
    p=Counter({(0,0,0,0):1})
    for i in range(3): p=mul(p,hook(al[i],be[s[i]]))
    for e,c in p.items(): f[e]+=(fix-1)*c       # chi^(2,1) = fixed points - 1
al4=(4,3,2,1)
Q=[[f[tuple(al4[t]+(t==i)+(t==j) for t in range(4))] for j in range(4)] for i in range(4)]
print("Hessian",Q); assert Q==[[0,0,2,3],[0,0,3,6],[2,3,3,16],[3,6,16,16]]
V=[(12,-6,1,0),(-6,4,0,1)]
G=[[sum(v[i]*Q[i][j]*w[j] for i in range(4) for j in range(4)) for w in V] for v in V]
print("Gram",G,"det",G[0][0]*G[1][1]-G[0][1]**2)
