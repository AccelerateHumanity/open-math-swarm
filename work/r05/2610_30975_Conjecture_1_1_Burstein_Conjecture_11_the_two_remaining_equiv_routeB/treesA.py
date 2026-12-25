# Models for (A). A-state: forest in postorder, stored as tuple l(h) (leftmost descendant index,1-based). B-state: tuple M.
from functools import lru_cache
from itertools import product, permutations
def Aops(s,k):
    m=len(s)
    if k=='X': return [s+(1,)]
    e=1 if k=='x' else 0
    r=[]
    for j in range(1,m+1):
        a=sum(1 for h in range(j+1,m+1) if s[h-1]<=j)
        r.append(s[:j]+(j+1,)*(a+e))
    return r
def Bops(s,k):
    m=len(s)
    if k=='X': return [s+(m+1,)]
    e=1 if k=='x' else 0
    return [s[:s[g-1]]+(s[g-1],)*(m-g+e) for g in range(1,m+1)]
@lru_cache(None)
def cnt(which,s,w):
    if not w: return 1
    return sum(cnt(which,t,w[1:]) for t in (Aops if which=='A' else Bops)(s,w[0]))
def avoids(p,pat):
    from itertools import combinations
    k=len(pat)
    for c in combinations(p,k):
        if all((c[a]<c[b])==(pat[a]<pat[b]) for a in range(k) for b in range(a)): return False
    return True
def brute(n,pat):
    from collections import Counter
    C=Counter()
    for p in permutations(range(1,n+1)):
        if avoids(p,pat):
            dt={p[i] for i in range(n-1) if p[i]>p[i+1]}; m=0; rl=set()
            for v in reversed(p):
                if v>m: rl.add(v); m=v
            C[(frozenset(dt),frozenset(rl))]+=1
    return C
if __name__=="__main__":
    for n in range(1,8):
        bad=0
        for tail in product('xyX',repeat=n-1):
            w=('X',)+tail
            if cnt('A',(),w)!=cnt('B',(),w): bad+=1
        print(n,'words mismatched',bad, sum(cnt('A',(),('X',)+t) for t in product('xX',repeat=n-1)),flush=True)
    # model vs brute: words with letters; last letter status: the smallest RL-max; Y = X then no X
    for n in range(1,8):
        for which,pat in (('A',(2,3,1,4)),('B',(3,1,2,4))):
            C=brute(n,pat); ok=True
            from collections import Counter
            # Destop subset S counts, RLmax set R
            for R in [frozenset([n]+[i for i in range(1,n) if b>>(i-1)&1]) for b in range(2**(n-1))]:
                last=min(R)
                for b in range(2**n):
                    S={i for i in range(1,n+1) if b>>(i-1)&1}
                    if not (R-{last})<=S or last in S: continue
                    w=tuple('X' if v in R else ('x' if v in S else 'y') for v in range(n,0,-1))
                    c=sum(v for (d,r),v in C.items() if r==R and d<=S)
                    if c!=cnt(which,(),w): ok=False
            print(n,pat,ok,sum(C.values()),flush=True)
    # isomorphism of generating trees by depth
    ids={}
    @lru_cache(None)
    def can(which,s,d):
        if d==0: return 0
        key=tuple(tuple(sorted(can(which,t,d-1) for t in (Aops if which=='A' else Bops)(s,k))) for k in 'xyX')
        return ids.setdefault((d,key),len(ids)+1)
    for d in range(1,9): print('iso depth',d,can('A',(),d)==can('B',(),d),flush=True)
