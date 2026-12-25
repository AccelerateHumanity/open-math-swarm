"""Additivity N(xy)=N(x)+N(y) when x does not end and y does not begin with a^m,
checked exhaustively beyond the lengths where S_m x S_m is non-empty; plus random long words."""
from itertools import product
import random
def N(w,m): return sum(1 for i in range(len(w)-2*m) if not any(w[i:i+2*m]) and w[i+2*m]!=0)
starts=lambda w,m: len(w)>=m and not any(w[:m])
ends=lambda w,m: len(w)>=m and not any(w[-m:])
for q,m,L in [(2,1,8),(2,2,9),(3,1,6),(3,2,6),(2,3,9)]:
    W=[w for n in range(L+1) for w in product(range(q),repeat=n)]
    X=[(w,N(w,m)) for w in W if not ends(w,m)]; Y=[(w,N(w,m)) for w in W if not starts(w,m)]
    for x,i in X:
        for y,j in Y: assert N(x+y,m)==i+j
    print("additive",(q,m),"each length<=",L,len(X)*len(Y),flush=True)
random.seed(1)
for q,m in [(2,2),(2,3),(3,1),(3,2),(4,2)]:
    pool=[]
    while len(pool)<1200:
        w=[]
        while len(w)<30: w+= [0]*random.randint(0,2*m+1)+[random.randrange(1,q)]
        w+=[0]*random.randint(0,m)
        w=tuple(w)
        if N(w,m)%2 and not starts(w,m) and not ends(w,m): pool.append(w)
    for x in pool:
        for y in pool[:300]: assert N(x+y,m)%2==0
    print("random product-free",(q,m),1200*300,flush=True)
