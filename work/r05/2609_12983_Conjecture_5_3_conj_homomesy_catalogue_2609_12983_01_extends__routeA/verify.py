"""Checks each lemma of writeup.md for delta=0 (paths weakly above the diagonal of an a x b box).
Words are tuples, 1 = north, 0 = east.  Usage: verify.py MAX_A MAX_SUM"""
import sys
from math import gcd
def paths(a,b):
    out=[]
    def rec(w,n,e):
        if n==a and e==b: out.append(tuple(w)); return
        if n<a: w.append(1); rec(w,n+1,e); w.pop()
        if e<b and a*(e+1)<=b*n: w.append(0); rec(w,n,e+1); w.pop()
    rec([],0,0); return out
# order ideal: rows i=1..a-1, x[i]= # of boxes between nu and the path in row i, boxes counted from nu leftwards.
def row_ideal(w,a,b):
    """definition U(x)=D(Row x): antichain of raising corners EN of x becomes the set of NE corners of Row x"""
    # box = (e,n): unit square with lower-left corner (e,n)
    pts=[];e=n=0
    for i,s in enumerate(w):
        if s==0 and i+1<len(w) and w[i+1]==1: pts.append((e,n))   # EN corner: box above-left is addable
        if s: n+=1
        else: e+=1
    # Row(x) = lowest path containing these boxes: E-height at column e is max(ceil(a(e+1)/b), n0+1 for boxes (e0,n0) with e0<=e)
    H=[];m=0
    for c in range(b):
        for (e0,n0) in pts:
            if e0==c: m=max(m,n0+1)
        H.append(max(m,-(-a*(c+1)//b)))
    out=[];h=0
    for c in range(b):
        out+= [1]*(H[c]-h)+[0]; h=H[c]
    out+=[1]*(a-h)
    return tuple(out)
def ddeg(w,a,b):
    "NE corners whose flip stays weakly above the diagonal"
    n=e=0;c=0
    for i in range(len(w)-1):
        if w[i]==1 and w[i+1]==0 and a*(e+1)<=b*n: c+=1
        if w[i]: n+=1
        else: e+=1
    return c
def pro(w,a,b):
    w=list(w);ups=0;n=e=0
    for i in range(len(w)-1):
        if w[i]==1 and w[i+1]==0:
            if a*(e+1)<=b*n: w[i],w[i+1]=0,1
        elif w[i]==0 and w[i+1]==1: w[i],w[i+1]=1,0; ups+=1
        if w[i]: n+=1
        else: e+=1
    return tuple(w),ups
def succ(w,a,b):
    "0-based: matching E step of each non-final step; None -> singleton/last of block"
    pass
def partition(w,a,b):
    """blocks: N opens a block; E at position p joins/extends the top open block.  Stack rule from decomposition."""
    raise NotImplementedError
def orbits(P,f):
    seen=set()
    for p in P:
        if p in seen: continue
        o=[];q=p
        while q not in seen: seen.add(q);o.append(q);q=f(q)
        assert q==p
        yield o
if __name__=="__main__":
    A,S=int(sys.argv[1]),int(sys.argv[2])
    for a in range(2,A+1):
        for b in range(a+1,S-a+1):
            if gcd(a,b)>1: continue
            P=paths(a,b);N=a+b-1;T=(a-1)*(b-1)
            R=[]
            for o in orbits(P,lambda w:row_ideal(w,a,b)):
                assert N%len(o)==0
                s=sum(ddeg(w,a,b) for w in o); assert s*N==T*len(o),(a,b,o)
                R.append((len(o),s))
            Q=[]
            for o in orbits(P,lambda w:pro(w,a,b)[0]):
                assert N%len(o)==0
                u=0
                for w in o:
                    v,ups=pro(w,a,b);u+=ups
                    # t = first index with E step crossing below line through (0,1)
                    n=e=0
                    for t in range(1,len(w)):
                        if w[t]==0 and a*(e+1)>b*n: break
                        if w[t]: n+=1
                        else: e+=1
                    assert v==w[1:t]+(1,)+w[t+1:]+(0,) and ups==a-1-n
                assert u*N==T*len(o)
                Q.append((len(o),u))
            assert sorted(R)==sorted(Q)
            print(a,b,len(P),len(R),"ok",flush=True)
