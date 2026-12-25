"""Independent check of the meaning of Swarm.Statement at the counterexample: literal sums over trajectories,
hypotheses, expectations, and loop-free variants (exact rationals)."""
from fractions import Fraction as F
from itertools import product
A=[[2048,256,0,1792],[1024,2048,1024,0],[0,256,2048,1792],[7,0,7,4082]]; B=[8,2,8,2048]
P=[[F(a,4096) for a in r] for r in A]; pi=[F(b,2066) for b in B]; V=range(4)
assert all(sum(r)==1 for r in P) and sum(pi)==1
assert all(sum(pi[x]*P[x][y] for x in V)==pi[y] for y in V)
assert all(pi[x]*P[x][y]==pi[y]*P[y][x] for x in V for y in V)
Q=[[2*P[x][y]-(x==y) for y in V] for x in V]; assert all(q>=0 for r in Q for q in r)
c=[[0,1,0,7],[1,0,1,0],[0,1,0,7],[7,0,7,2034]]
assert all(Q[x][y]==F(c[x][y],sum(c[x])) for x in V for y in V)
def pp(w):
    p=pi[w[0]]
    for a,b in zip(w,w[1:]): p*=P[a][b]
    return p
one=[F(0)]*5; many=[F(0)]*5
for w in product(V,repeat=5): one[len(set(w))]+=pp(w)
W=[(set(w),pp(w)) for w in product(V,repeat=3)]
for a,p in W:
    for b,q in W: many[len(a|b)]+=p*q
assert sum(one)==1==sum(many)
for y in range(1,5): print("y",y,"many",sum(many[y:]),"one",sum(one[y:]),"ok" if sum(many[y:])>=sum(one[y:]) else "FAILS")
print("E many, one",float(sum(i*x for i,x in enumerate(many))),float(sum(i*x for i,x in enumerate(one))))
# range law by dynamic programming, general network
def law(c,t,lazy):
    n=len(c); d=[sum(r) for r in c]; T=sum(d); cur={(x,1<<x):F(d[x],T) for x in range(n)}
    for _ in range(t):
        new={}
        for (x,m),p in cur.items():
            if lazy: new[x,m]=new.get((x,m),0)+p/2; p=p/2
            for y in range(n):
                if c[x][y]: k=(y,m|1<<y); new[k]=new.get(k,0)+p*F(c[x][y],d[x])
        cur=new
    o={}
    for (x,m),p in cur.items(): o[m]=o.get(m,0)+p
    return o
def test(c,t1,t2,y,lazy):
    L1,L2=law(c,t1,lazy),law(c,t2,lazy)
    a=sum(p*q for m,p in L1.items() for l,q in L2.items() if bin(m|l).count('1')>=y)
    b=sum(p for m,p in law(c,t1+t2,lazy).items() if bin(m).count('1')>=y)
    return a,b
# loop-free weighted graph: light path v0..v5, h=6 joined to v0 and v5, h'=7 joined to h by a heavy edge W and to v0 (triangle v0,h,h')
for W in (10**3,10**5,10**7):
    c=[[0]*8 for _ in range(8)]
    def e(a,b,w): c[a][b]=c[b][a]=w
    for i in range(5): e(i,i+1,1)
    e(5,6,1); e(0,6,1); e(0,7,1); e(6,7,W)
    for lazy in (False,True):
        a,b=test(c,3,3,7,lazy); print("loop-free W",W,"lazy",lazy,"t=(3,3) y=7",float(a),float(b),"FAILS" if a<b else "holds")
