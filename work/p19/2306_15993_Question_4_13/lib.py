import itertools,random
from functools import lru_cache
def trip(p,t): return tuple(x for x in p if x in t)
def laws_ok(s,t): return any(all(q[i]!=x for q in s) for x in t for i in range(3))
def patterns(D,n):
    """dict (i,j,k)-> set of patterns, i<j<k"""
    pat={t:set() for t in itertools.combinations(range(n),3)}
    for p in D:
        pos=[0]*n
        for i,x in enumerate(p): pos[x]=i
        for t in pat: pat[t].add(tuple(sorted(t,key=pos.__getitem__)))
    return pat
def is_cd(D,n): return all(laws_ok(s,t) for t,s in patterns(D,n).items())
def addable_closure(D,n):
    """M(D): all orders R with D+{R} a Condorcet domain (contains D). Built by inserting alternatives one at a time."""
    pat=patterns(D,n)
    allow={t:{q for q in itertools.permutations(t) if laws_ok(s|{q},t)} for t,s in pat.items()}
    cur=[(0,)]
    for z in range(1,n):
        nxt=[]
        for p in cur:
            m=len(p); ok=[True]*(m+1)
            for i in range(m):
                for j in range(i+1,m):
                    x,y=p[i],p[j]; A=allow[(x,y,z) if x<y else (y,x,z)]
                    if (z,x,y) not in A:
                        for k in range(0,i+1): ok[k]=False
                    if (x,z,y) not in A:
                        for k in range(i+1,j+1): ok[k]=False
                    if (x,y,z) not in A:
                        for k in range(j+1,m+1): ok[k]=False
            nxt+= [p[:k]+(z,)+p[k:] for k in range(m+1) if ok[k]]
        cur=nxt
    return set(cur)
def is_maximal(D,n):
    return is_cd(D,n) and addable_closure(D,n)==set(D)
def connected(D):
    S=set(D); st=[S.pop()]
    while st:
        p=st.pop()
        for i in range(len(p)-1):
            q=p[:i]+(p[i+1],p[i])+p[i+2:]
            if q in S: S.remove(q); st.append(q)
    return not S
def missing(D,n):
    r=[]
    for a in range(n):
        for b in range(n):
            if a!=b and all(p.index(a)<p.index(b) for p in D): r.append((a,b))
    return r
def random_pp(n,start=None):
    ts=list(itertools.combinations(range(n),3)); perms=list(itertools.permutations(range(n))); random.shuffle(perms)
    D=[]; pats={t:set() for t in ts}
    for p in perms:
        new={}
        for t in ts:
            q=trip(p,t)
            if q in pats[t]: continue
            s=pats[t]|{q}
            if not any(all(u[i]!=x for u in s) for x in t for i in (0,2)): break
            new[t]=s
        else: pats.update(new); D.append(p)
    return set(D)
def a_edges(D,a):
    """edges of D that swap a: list of (p,i) with p[i]==a and the swap of positions i,i+1 in D"""
    S=set(D); r=[]
    for p in S:
        i=p.index(a)
        if i+1<len(p) and p[:i]+(p[i+1],a)+p[i+2:] in S: r.append((p,i))
    return r
def cells(D,a):
    c={}
    for p in D: c.setdefault(frozenset(p[:p.index(a)]),[]).append(p)
    return c
def clone(D,a,n,cell,k=1):
    """replace a by block a,n,n+1,..,n+k-1 (k clones); block fully reversed along a fixed chain only on `cell`"""
    blk=(a,)+tuple(range(n,n+k)); out=set()
    for p in D:
        i=p.index(a); out.add(p[:i]+blk+p[i+1:])
    for p,i in a_edges(D,a):
        c=p[i+1]
        for m in range(1,k+1): out.add(p[:i]+blk[:m]+(c,)+blk[m:]+p[i+2:])
    for ch in chain(blk):
        for p in D:
            i=p.index(a)
            if frozenset(p[:i])==cell: out.add(p[:i]+ch+p[i+1:])
    return out
def chain(blk):
    """a maximal single-crossing chain that is a maximal CD (each two consecutive switches share an alternative)"""
    cur=list(blk); m=len(blk); r=[tuple(cur)]
    # reduced word zigzag: move first letter to the end, then the current last-but-one back ...
    lo,hi=0,m-1; d=1
    while lo<hi:
        rng=range(lo,hi) if d==1 else range(hi-1,lo-1,-1)
        for i in rng:
            cur[i],cur[i+1]=cur[i+1],cur[i]; r.append(tuple(cur))
        if d==1: hi-=1
        else: lo+=1
        d=-d
    return r
