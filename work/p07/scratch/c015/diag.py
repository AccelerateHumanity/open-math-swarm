import itertools, sys
from pysat.solvers import Cadical153
def comps(n,t):
    if t==1: yield (n,); return
    for i in range(n+1):
        for r in comps(n-i,t-1): yield (i,)+r
def run(t,r,n,diag=True):
    types=list(comps(n,t)); idx={m:i for i,m in enumerate(types)}
    var=lambda i,c: i*r+c+1
    cl=[]
    for i in range(len(types)):
        cl.append([var(i,c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1+1,r): cl.append([-var(i,c1),-var(i,c2)])
    D=[idx[tuple(n if b==a else 0 for b in range(t))] for a in range(t)]
    for k in range(1,n+1):
        for mu in comps(n-k,t):
            line=[idx[tuple(mu[b]+(k if b==a else 0) for b in range(t))] for a in range(t)]
            if k==n:
                if diag:
                    for x in line[1:]:
                        for c in range(r): cl.append([-var(line[0],c),var(x,c)])
                    continue
            for c in range(r): cl.append([-var(x,c) for x in line])
    s=Cadical153(bootstrap_with=cl); return s.solve()
for (t,r,N) in [(3,2,4),(2,3,3),(2,4,4),(4,2,13),(3,3,21)]:
    for n in range(1,N+1):
        a=run(t,r,n,True); b=run(t,r,n,False)
        print(t,r,n,"diag-only sym:",a,"linefree sym:",b,flush=True)
