# Exact check of the reported pairs; f = LHS - RHS of equation (3.1)
from itertools import permutations
f=lambda l,x:sum(t*t for t in x)+l[2]*x[0]*x[1]+l[0]*x[1]*x[2]+l[1]*x[2]*x[0]-(3+sum(l))*x[0]*x[1]*x[2]
P=[((2,0,4),(1849,386,1),(1849,37,6)),((2,3,0),(2209,281,1),(2209,139,2)),((2,1,5),(4096,703,1),(4096,57,7)),
((2,0,1),(4489,937,1),(4489,265,3)),((2,2,6),(7921,1156,1),(7921,81,8))]
for l,x,y in P:
    assert f(l,x)==f(l,y)==0 and x[0]==y[0] and x!=y
    assert all(t[0]>=t[1]>=t[2]>0 for t in (x,y))
    # Remark 8.3: move both triples to every positional order, permuting lambda alike
    for s in permutations(range(3)):
        q=lambda v:tuple(v[i] for i in s)
        assert f(q(l),q(x))==f(q(l),q(y))==0
    print(l,x,y,"ok; other lambda assignments that work:",
      sorted({m for m in permutations(l) if f(m,x)==f(m,y)==0}))
