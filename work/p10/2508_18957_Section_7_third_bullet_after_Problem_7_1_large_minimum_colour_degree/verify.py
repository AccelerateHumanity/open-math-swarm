"""Brute-force one gadget with its whole attachment set S in class 2 (classes 0,1,2),
building the explicit coloured edges.  Expect 0 valid labellings when p is odd, w>q, s>max(p,w);
also compute the colour degrees of the full graph on 3s-2 base vertices (gadget multiplicities)."""
from itertools import product
from math import comb
def valid(p,q,w,s):
    P=[('P',i) for i in range(p)];Q=[('Q',i) for i in range(q)]
    W=[('W',i) for i in range(w)];S=[('S',i) for i in range(s)]
    nb={v:([],[]) for v in P+Q+W+S}
    def join(X,Y,c):
        for x in X:
            for y in Y: nb[x][c].append(y); nb[y][c].append(x)
    join(P,Q,0);join(P,W,0);join(W,S,0);join(Q,W,1);join(P,S,1);join(Q,S,1)
    G=P+Q+W; n=0
    for lab in product(range(3),repeat=len(G)):
        f=dict(zip(G,lab)); f.update({v:2 for v in S})
        n+=all(2*sum(f[u]==f[v] for u in nb[v][c])<=len(nb[v][c]) for v in G for c in (0,1))
    inc=comb(3*s-3,s-1)  # gadgets containing a given base vertex
    mind=min([len(nb[v][c]) for v in G for c in (0,1)]+[inc*w,inc*(p+q)])
    return n,mind
for t in [(1,1,2,3),(1,2,3,4),(3,1,2,4),(3,2,3,4),(3,3,4,5)]:
    print(t,"valid labellings, min colour degree:",valid(*t))
print("controls (hypothesis violated):")
for t in [(2,1,2,3),(1,2,2,3),(2,2,3,4)]: print(t,valid(*t))
