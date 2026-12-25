"""Exact checks for the counterexample to Conjecture 6.5 of arXiv:2404.10870.
1. BFS in G (generators A x A): word length = max(|u|,|v|) on the ball of radius R.
2. Exact E|x_n| in G, E|x_n| in G/N and the second moment bound, from the law of |x_n| on the 4-regular tree."""
from fractions import Fraction as Q
A="xXyY"; inv=dict(zip("xXyY","XxYy"))
def mul(w,a): return w[:-1] if w and w[-1]==inv[a] else w+a
R=4
dist={("",""):0}; fr=[("","")]
for r in range(1,R+1):
    new=[]
    for u,v in fr:
        for a in A:
            for b in A:
                g=(mul(u,a),mul(v,b))
                if g not in dist: dist[g]=r; new.append(g)
    fr=new
assert all(d==max(len(u),len(v)) for (u,v),d in dist.items())
words=[""]; lev=[""]
for r in range(R):
    lev=[w+a for w in lev for a in A if not(w and w[-1]==inv[a])]; words+=lev
assert len(dist)==sum((len(u)-len(v))%2==0 for u in words for v in words)
print("BFS: ball of radius",R,"has",len(dist),"elements; |g| = max(|u|,|v|) on all of them")
p=[Q(1)]
for n in range(1,401):
    q=[Q(0)]*(n+1)
    for d,x in enumerate(p):
        if d==0: q[1]+=x
        else: q[d+1]+=x*Q(3,4); q[d-1]+=x*Q(1,4)
    p=q
    assert sum(x*(d-Q(n,2))**2 for d,x in enumerate(p))<=Q(3*n,4)
    if n in(1,2,10,50,100,200,400):
        e=sum(d*x for d,x in enumerate(p)); c=0; m=0
        for d,x in enumerate(p):
            m+=d*(2*x*c+x*x); c+=x
        print(n,"E|x_n|/n in G/N: %.4f   in G: %.4f"%(e/n,m/n))
