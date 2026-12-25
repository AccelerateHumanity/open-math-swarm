# does deleting an alternative from a peak-pit maximal CD give a maximal CD?
import itertools,sys,random
from collections import Counter
n=int(sys.argv[1]); N=int(sys.argv[2]) if len(sys.argv)>2 else 0
def full(X,laws,orders):
    return [p for p in orders if all(p_ok(p,t,l) for t,l in laws.items())]
def trip(p,t): return tuple(x for x in p if x in t)
def lawsof(D,t):
    s={trip(p,t) for p in D}
    return [(x,i) for x in t for i in range(3) if all(q[i]!=x for q in s)]
def is_max(D,m):
    S=set(D); ts=list(itertools.combinations(range(m),3))
    bad={}
    for t in ts:
        s={trip(p,t) for p in D}
        bad[t]={q for q in itertools.permutations(t) if not any(all(r[i]!=x for r in s|{q}) for x in t for i in range(3))}
    return all(p in S or any(trip(p,t) in bad[t] for t in ts) for p in itertools.permutations(range(m)))
ts=list(itertools.combinations(range(n),3)); perms=list(itertools.permutations(range(n)))
seen={}
def leaf():
    # random greedy maximal peak-pit domain containing id
    D=[tuple(range(n))]; r=perms[:]; random.shuffle(r); pats={t:{t} for t in ts}
    P=[(x,i) for x in range(3) for i in (0,2)]
    for p in r:
        new={}
        for t in ts:
            q=trip(p,t)
            if q in pats[t]: continue
            s=pats[t]|{q}
            if not any(all(u[i]!=t[x] for u in s) for x,i in P): break
            new[t]=s
        else:
            pats.update(new); D.append(p)
    return frozenset(D)
c=Counter()
for _ in range(N):
    D=leaf()
    if D in seen: continue
    seen[D]=1
    if not is_max(D,n): c['notmaxCD']+=1; continue
    c['max']+=1
    if any(len({trip(p,t) for p in D})<4 for t in ts): c['noncop']+=1
    for z in range(n):
        E={tuple(x-(x>z) for x in p if x!=z) for p in D}
        c[('restr max',is_max(E,n-1))]+=1
print(n,c)
