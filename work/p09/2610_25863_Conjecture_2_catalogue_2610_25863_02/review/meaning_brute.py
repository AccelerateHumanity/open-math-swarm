# exact lambda_k^m from the definition (BFS distances) by backtracking, small cases with values given in the paper
import sys; sys.path.insert(0,'')
from itertools import combinations
def dist(n,adj):
    D=[]
    for s in range(n):
        d={s:0};q=[s]
        for u in q:
            for v in adj[u]:
                if v not in d: d[v]=d[u]+1;q.append(v)
        D.append(d)
    return D
def lam(n,adj,m,k):
    D=dist(n,adj);S=0
    while True:
        sets=[c for c in combinations(range(S+1),m) if all(c[i+1]-c[i]>=k+1 for i in range(m-1))]
        ok={d:[sum(1<<j for j,b in enumerate(sets) if all(abs(x-y)>=k+1-d for x in a for y in b)) for a in sets] for d in range(1,k+1)}
        full=(1<<len(sets))-1
        def rec(v,dom):
            if v==n: return True
            c=dom[v]
            while c:
                i=(c&-c).bit_length()-1;c&=c-1
                nd=dom[:];good=True
                for w in range(v+1,n):
                    d=D[v][w]
                    if d<=k:
                        nd[w]&=ok[d][i]
                        if not nd[w]: good=False;break
                if good and rec(v+1,nd): return True
            return False
        if sets and rec(0,[full]*n): return S
        S+=1
cyc=lambda n:[[(i-1)%n,(i+1)%n] for i in range(n)]
def show(name,v,e): print(name,v,'paper',e,'OK' if v==e else 'DIFF',flush=True)
show('C11 m3 k1',lam(11,cyc(11),3,1),6)
show('C7 m6 k1',lam(7,cyc(7),6,1),13)
show('K3 m2 k2',lam(3,cyc(3),2,2),2*(6-1))
show('K1,2 m2 k2',lam(3,[[1,2],[0],[0]],2,2),8)
for p in (2,3,4,5):
    for m in (1,2,3): show(f'C{2*p+1} m{m} k1',lam(2*p+1,cyc(2*p+1),m,1),2*m+-(-m//p)-1)
for k in (1,2,3):
    for m in (1,2):
        c=((k+1)**2+1)//2
        print('k',k,'m',m,'bound',c*m,[(n,lam(n,cyc(n),m,k)) for n in range(3,13)],flush=True)
