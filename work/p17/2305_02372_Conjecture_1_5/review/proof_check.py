"""Independent exact check. V_n = min over partitions of N into n intervals, centres = conditional means.
Truncation is rigorous: with last cell [s,oo) the cost is at least F(s) = best cost of {1..s-1}
with n-1 cells, which is nondecreasing in s; stop once F(s) > best value found."""
from fractions import Fraction as Q
from itertools import permutations
import sys
def solve(head, n):
    k=len(head)+1
    q=lambda j: head[j-1] if j<k else Q(1,2**j)
    S=[(Q(0),)*3]                       # prefix sums of q, jq, j^2 q
    def pre(j):
        while len(S)<=j:
            i=len(S); a=S[-1]; S.append((a[0]+q(i),a[1]+i*q(i),a[2]+i*i*q(i)))
        return S[j]
    def err(m0,m1,m2): return m2-m1*m1/m0
    def cell(a,b): x=pre(a-1);y=pre(b); return err(*(y[i]-x[i] for i in range(3)))
    def tail(s):
        if s>=k:                        # sum_{i>=0} 2^-i, i2^-i, i^2 2^-i = 2,2,6
            w=Q(1,2**s); return err(2*w,(2*s+2)*w,(2*s*s+4*s+6)*w)
        w=tuple(Q(0) for _ in range(3)); c=Q(1,2**k)
        t=(2*c,(2*k+2)*c,(2*k*k+4*k+6)*c); x=pre(s-1);y=pre(k-1)
        return err(*(y[i]-x[i]+t[i] for i in range(3)))
    F=[{} for _ in range(n)]            # F[c][b]=(cost, list of partitions (starts)) of 1..b in c cells
    F[0][0]=(Q(0),[()])
    best=None;opts=[];s=n;b=0
    while True:
        b=s-1
        for bb in range(1,b+1):
            for c in range(1,min(n-1,bb)+1):
                if bb in F[c]: continue
                o=None;l=[]
                for a in range(c,bb+1):
                    if a-1 not in F[c-1]: continue
                    v,ps=F[c-1][a-1]; v=v+cell(a,bb)
                    if o is None or v<o: o=v;l=[p+(a,) for p in ps]
                    elif v==o: l+=[p+(a,) for p in ps]
                F[c][bb]=(o,l)
        f,ps=F[n-1][b]
        if best is not None and f>best: return best,opts
        v=f+tail(s)
        if best is None or v<best: best=v;opts=[p+(s,) for p in ps]
        elif v==best: opts+=[p+(s,) for p in ps]
        s+=1
# control: Prop. 5.1 of the paper (non-permutation), V_5 = 29/624
v,o=solve((Q(149,200),Q(1,200)),5); print("control Prop 5.1:",v,o)
tot=bad=0
for k in range(2,7):
    for h in permutations([Q(1,2**i) for i in range(1,k)]):
        for n in range(k+2,k+(6 if k<6 else 4)):
            v,o=solve(h,n); tot+=1
            ok=v==Q(8,3*2**n) and len(o)==2 and all(p[:n-2]==tuple(range(1,n-1)) for p in o)
            if not ok: bad+=1; print("BAD",h,n,v,o)
print("cases",tot,"bad",bad)
# is n>=k+2 used? n=k+1: count failures of the conclusion
f=c=0
for k in range(3,7):
    for h in permutations([Q(1,2**i) for i in range(1,k)]):
        n=k+1; v,o=solve(h,n); c+=1
        if any(p[:n-2]!=tuple(range(1,n-1)) for p in o): f+=1
print("n=k+1: conclusion fails in",f,"of",c)
f=c=0;ex=None
for k in range(4,7):
    for h in permutations([Q(1,2**i) for i in range(1,k)]):
        v,o=solve(h,k); c+=1
        if any(p[:k-2]!=tuple(range(1,k-1)) for p in o): f+=1; ex=ex or (h,v,o)
print("n=k: conclusion fails in",f,"of",c,"e.g.",ex)
