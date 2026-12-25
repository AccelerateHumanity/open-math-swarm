# independent count: explicit words, bipartite matchings by recursion over across words
from itertools import permutations
from functools import lru_cache
def cnt(w):
    n=len(w); black={(i,w[i]) for i in range(n)}
    did={};d=0
    for c in range(n):
        for r in range(n):
            if (r,c) in black: continue
            if r==0 or (r-1,c) in black: d+=1
            did[r,c]=d-1
    A=[]
    for r in range(n):
        cur=[]
        for c in range(n):
            if (r,c) in black:
                if cur:A.append(cur)
                cur=[]
            else: cur.append(did[r,c])
        if cur:A.append(cur)
    if len(A)!=d: return 0
    @lru_cache(None)
    def rec(i,u):
        if i==len(A): return 1
        return sum(rec(i+1,u|1<<x) for x in A[i] if not u>>x&1)
    return rec(0,0)
if __name__=="__main__":
    import random
    seen={}
    for w in permutations(range(8)):
        if w[0]>3: break
        v=cnt(w)
        if v%4==3: 
            seen.setdefault(v,[]).append([x+1 for x in w])
    print({k:(len(v),v[:4]) for k,v in seen.items()})
