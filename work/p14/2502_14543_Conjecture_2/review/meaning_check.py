# Independent check: the witness against the definitions printed in arXiv:2502.14543
# (H(n,q) as n-fold Cartesian product of K_3; L = D-A; SND via components of S+ and S-),
# and the same graph built from the Lean definition (Hamming distance exactly 1).
from itertools import product
from fractions import Fraction
def cart(n):
    V=[()]; E=set()
    for _ in range(n):
        W=[v+(a,) for v in V for a in range(3)]
        E={frozenset((tuple(x)+(a,),tuple(y)+(a,))) for x,y in map(tuple,E) for a in range(3)} | \
          {frozenset((v+(a,),v+(b,))) for v in V for a in range(3) for b in range(a)}
        V=W
    return V,E
def comps(S,adj):
    S=set(S); par={s:s for s in S}
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    for s in S:
        for t in adj[s]:
            if t in S: par[find(s)]=find(t)
    return len({find(s) for s in S})
def test(n,vals):
    V,E=cart(n)
    ham={frozenset((x,y)) for x in V for y in V if sum(a!=b for a,b in zip(x,y))==1}
    assert ham==E
    adj={v:[] for v in V}
    for e in E:
        x,y=tuple(e); adj[x].append(y); adj[y].append(x)
    f=dict(zip(sorted(V),vals)); assert len(vals)==3**n and any(vals)
    eig=all(len(adj[v])*f[v]-sum(f[w] for w in adj[v])==3*n*f[v] for v in V)
    p=comps([v for v in V if f[v]>0],adj); m=comps([v for v in V if f[v]<0],adj)
    print("n",n,"eigenfunction for 3n:",eig,"pos",p,"neg",m,"SND",p+m,"conjectured >=",n+1)
test(1,[1,-1,0]); test(1,[1,1,-2])
test(2,[-4,1,3,1,1,-2,3,-2,-1])
test(2,[-1,2,-1,-3,1,2,4,-3,-1])   # paper, Figure 4 left
test(3,[-16,15,1,4,-7,3,12,-8,-4,4,-5,1,4,-2,-2,-8,7,1,12,-10,-2,-8,9,-1,-4,1,3])
# paper, Figure 4 right (front, middle, back; each from top row)
test(3,[2,-3,1,-1,4,-3,-1,-1,2, -3,-8,11,4,4,-8,-1,4,-3, 1,11,-12,-3,-8,11,2,-3,1])
