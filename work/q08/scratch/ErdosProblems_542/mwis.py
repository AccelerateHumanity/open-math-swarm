# exhaustive max of sum 1/a over A in [1,n] with lcm(a,b)>n for distinct a,b; report all A with sum>1
import sys
from math import lcm
from fractions import Fraction
def solve(n):
    V=list(range(2,n+1))
    w={a:1.0/a for a in V}
    adj={a:set(b for b in V if b!=a and lcm(a,b)<=n) for a in V}
    best=[0.0]; hits=[]
    order=V  # smallest first (largest weight)
    def rec(cand,cur,curw):
        if not cand:
            if curw>1+1e-12: hits.append(tuple(cur))
            if curw>best[0]: best[0]=curw
            return
        # upper bound
        if curw+sum(w[a] for a in cand) <= min(best[0],1.0)-1e-12: return
        a=cand[0]
        rec([b for b in cand[1:] if b not in adj[a]],cur+[a],curw+w[a])
        rec(cand[1:],cur,curw)
    rec(order,[],0.0)
    return best[0],hits
N=int(sys.argv[1])
for n in range(2,N+1):
    b,h=solve(n)
    ex=[(A,sum(Fraction(1,a) for a in A)) for A in h]
    print(n,round(b,6),[(A,str(s)) for A,s in ex if s>1],flush=True)
