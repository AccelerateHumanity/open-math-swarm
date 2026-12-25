"""Exact checks (rational arithmetic) for the counterexamples to Question 3.6 of arXiv:2302.14241."""
from fractions import Fraction as F
from itertools import product
from math import comb
def sets_law(c, t, lazy=False):
    """law of the range (bitmask) of a stationary walk with t steps, conductances c"""
    n=len(c); d=[sum(r) for r in c]; T=sum(d)
    P=[[F(c[x][y],d[x]) for y in range(n)] for x in range(n)]
    if lazy: P=[[P[x][y]/2+(F(1,2) if x==y else 0) for y in range(n)] for x in range(n)]
    cur={(x,1<<x):F(d[x],T) for x in range(n)}
    for _ in range(t):
        new={}
        for (x,m),p in cur.items():
            for y in range(n):
                if P[x][y]: new[y,m|1<<y]=new.get((y,m|1<<y),0)+p*P[x][y]
        cur=new
    out={}
    for (x,m),p in cur.items(): out[m]=out.get(m,0)+p
    return out
def compare(c,ts,y,lazy=False):
    s=sum(p for m,p in sets_law(c,sum(ts),lazy).items() if bin(m).count('1')>=y)
    u={0:F(1)}
    for t in ts:
        new={}
        for m,p in u.items():
            for m2,q in sets_law(c,t,lazy).items(): new[m|m2]=new.get(m|m2,0)+p*q
        u=new
    return sum(p for m,p in u.items() if bin(m).count('1')>=y), s   # (many, one)
def cyc(L,w,W):
    """Theorem A graph: light path 0..L-1 (unit), both ends joined to h=L by weight w, loop W at h"""
    c=[[0]*(L+1) for _ in range(L+1)]
    for i in range(L-1): c[i][i+1]=c[i+1][i]=1
    c[0][L]+=w; c[L][0]+=w; c[L-1][L]+=w; c[L][L-1]+=w; c[L][L]=W
    return c
if __name__=="__main__":
    for name,c,ts,y in [("scout C4",cyc(3,1,100),(1,1,1),4),("scout C5",cyc(4,1,50),(2,2),5)]:
        print(name,ts,y,"many=%s one=%s"%compare(c,ts,y))
    for ts in [(2,1),(2,1,0),(1,1,1),(3,1),(2,2),(1,1,2),(4,1),(3,2),(2,1,1,1)]:
        t=sum(ts); k=len(ts); w=3
        for W in (100,1000,10**4,10**5,10**6):
            c=cyc(t,w,W); T=sum(map(sum,c)); a,b=compare(c,ts,t+1)
            assert b>=F(3,2**(t-2)*T)
            light=F(2*t-2+2*w,T)
            assert a<=F(2,2**(t-2)*T)+comb(k,2)*((t+1)*light)**2
            if a<b: break
        print("Theorem A",ts,"W=",W,"many=%s one=%s"%(a,b),"fails:",a<b)
    a,b=compare(cyc(3,7,2034),(2,2),4,True)
    print("Lean example (lazy, t=(2,2), y=4)",a,b,"fails:",a<b)
    for ts in [(3,1),(4,1)]:
        a,b=compare(cyc(3,1000,10**9),ts,4,True); print("lazy",ts,"y=4",float(a),float(b),"fails:",a<b)
