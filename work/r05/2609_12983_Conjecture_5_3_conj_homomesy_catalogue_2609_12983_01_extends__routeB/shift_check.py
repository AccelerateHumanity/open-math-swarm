"""Schedule model of Tam_delta(nu) and the one-step change of delta, tested exhaustively for small (a,b), all delta.
column c in range(b): H(c)=least i with b*i//a>c ; marked c: c < b*(H-1)//a + delta_H ; key: c-b*H (marked) or c.
schedule x: H<=x<=a, key p<key q and H p<=x q => x p<=x q.  Up/Dn/Row as in the Lean file.
Step: d = last marked column of maximal height k, unmark d.
phi(x) = schedule for the new order with cuts G~ : G~_j=G_j (j<=k); j>k: G_j-1 if G_j>G_{j-1} else min(A_j,G~_{j+1}).
Claims: Row' phi = phi Row ; row i of phi(x) non-empty iff row i of x (i<k) / of Row x (i>=k) is."""
from itertools import product
from math import gcd
import sys
def run(a,b,delta):
    n=a; C=range(b)
    H=[next(i for i in range(n+1) if b*i//a>c) for c in C]
    A=[sum(h<j for h in H) for j in range(n+2)]
    marked={c for c in C if c<b*(H[c]-1)//a+delta[H[c]-1]}
    def order(M): 
        key=[c-b*H[c] if c in M else c for c in C]; return sorted(C,key=lambda c:key[c])
    def scheds(o):
        res=[]
        def rec(t,x):
            if t==b: res.append(tuple(x)); return
            c=o[t]
            for v in range(H[c],n+1):
                if all(H[p]>v or x[p]<=v for p in o[:t]): x[c]=v; rec(t+1,x)
            x[c]=None
        rec(0,[None]*b); return res
    def rdy(o,x,t,i): return all(H[p]>i or x[p]<=i for p in o[:t])
    def Up(o,x): return frozenset((c,x[c]) for t,c in enumerate(o) if x[c]<n and all(x[q]!=x[c] for q in o[t+1:]))
    def Dn(o,x): return frozenset((c,i) for t,c in enumerate(o) for i in range(H[c],x[c]) if rdy(o,x,t,i) and not any(rdy(o,x,t,j) for j in range(i+1,x[c])))
    def cuts(x): return tuple(sum(v<j for v in x) for j in range(n+2))
    M=set(marked)
    while M:
        k=max(H[c] for c in M); d=max(c for c in M if H[c]==k)
        o=order(M); o2=order(M-{d})
        X=scheds(o);Y=scheds(o2); D={Dn(o,x):x for x in X}; D2={Dn(o2,x):x for x in Y}; byc={cuts(y):y for y in Y}
        assert len(X)==len(Y)==len(D)==len(D2)==len(byc)
        def phi(x):
            G=cuts(x); T=list(G)
            for j in range(n,k,-1): T[j]=G[j]-1 if G[j]>G[j-1] else min(A[j],T[j+1])
            return byc[tuple(T)]
        for x in X:
            y=D[Up(o,x)]; assert D2[Up(o2,phi(x))]==phi(y)
            for i in range(n): assert (i in phi(x))==(i in (x if i<k else y))
        M-={d}
    return len(marked)
for a in range(1,6):
    for b in range(a+1,10 if a<5 else 8):
        if gcd(a,b)>1: continue
        nu=[b*i//a-b*(i-1)//a for i in range(1,a+1)]; cnt=0
        for dl in product(*[range(v+1) for v in nu]): cnt+=run(a,b,dl)
        print(a,b,"steps",cnt,"ok",flush=True)
