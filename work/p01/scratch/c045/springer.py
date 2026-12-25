# 2606.07507: Conj 7.2 and 7.5 against the pairing phi_sigma (x_j=-x_i on cups, x_i^2=0)
import itertools,sys
from collections import defaultdict
def match(n):
    if n==0: yield []; return
    for m in range(1,n,2):
        for a in match(m-1):
            for b in match(n-m-1):
                yield [(0,m)]+[(i+1,j+1) for i,j in a]+[(i+m+1,j+m+1) for i,j in b]
def mul(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items(): r[tuple(map(sum,zip(a,b)))]+=x*y
    return r
def sgn(a,n):
    if sorted(a)!=list(range(n)): return 0
    s=1
    for i in range(n):
        for j in range(i+1,n):
            if a[i]<a[j]: s=-s
    return s
def dd(p,k):
    r=defaultdict(int)
    for a,x in p.items():
        s,t=a[k],a[k+1]; lo,hi=min(s,t),max(s,t); e=1 if s>t else -1
        for m in range(hi-lo):
            b=list(a); b[k]=hi-1-m; b[k+1]=lo+m; r[tuple(b)]+=e*x
    return {a:c for a,c in r.items() if c}
for n in (2,4,6,8,10):
    l=n//2; bad72=bad75=cnt=0
    for M in match(n):
        cnt+=1
        S=[sum(1 for a,b in M if a<=j) for j in range(n)]
        base=tuple(2*(l-S[j]) for j in range(n)); P={base:1}
        for i,j in M:
            if j-i>1:
                q={}
                for k in range(i,j): q[tuple(1 if i<=t<j and t!=k else 0 for t in range(n))]=1
                P=mul(P,q)
        order=sorted(M,key=lambda c:c[1]-c[0])
        Q=None
        if n<=6:
            Q={tuple(range(n-1,-1,-1)):1}
            for i,j in reversed(order):
                R=defaultdict(int)
                for k in range(i,j):
                    for a,c in dd(Q,k).items(): R[a]+=c
                Q=R
        cupof={}
        for t,(i,j) in enumerate(M): cupof[i]=(t,1); cupof[j]=(t,-1)
        ok72=ok75=True
        for c in itertools.combinations_with_replacement(range(n),l):
            f=[0]*n
            for i in c: f[i]+=1
            ph=0
            if len({cupof[i][0] for i in c})==l:
                ph=1
                for i in c: ph*=cupof[i][1]
            if sum(x*sgn([u+v for u,v in zip(a,f)],n) for a,x in P.items())!=ph: ok72=False
            if Q is not None and sum(x*sgn([u+v for u,v in zip(a,f)],n) for a,x in Q.items())!=ph: ok75=False
        bad72+=not ok72; bad75+=not ok75
    print(n,cnt,"bad72",bad72,"bad75",bad75,flush=True)
