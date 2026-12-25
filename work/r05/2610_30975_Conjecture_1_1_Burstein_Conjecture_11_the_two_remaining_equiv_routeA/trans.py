# slot (Laguerre-history) transfer systems. State END='E'.
from collections import Counter
from functools import lru_cache
from itertools import product
INF=99
# 231 world: state = tuple s of bits (allowed?) of slots 1..k-1 ; slot k always allowed
def stepA(s,t):
    o=[]; n=len(s)
    if s=='E': return o
    if t=='M':
        o.append(s); o.append(s[:-1] if n else 'E')
    else:
        for j in range(n):
            if s[j]:
                q=n-j-1
                if t=='D': o.append(s[:j]+(1,)+(0,)*q); o.append(s[:j]+(0,)*q)
                else: o.append(s[:j]+(1,0)+(0,)*q); o.append(s[:j]+(0,)+(0,)*q)
        if t=='U': o.append(s+(1,)); o.append(s)
    return o
# 312 world: state = tuple f(1..k-1), values index of block (1-based) completing the first ascent, or INF
def stepB(f,t):
    o=[]
    if f=='E': return o
    k=len(f)+1
    if t=='M':
        o.append(f)
        if k==1: o.append('E')
        else: o.append(tuple(INF if x==k-1 else x for x in f[:-1]))
        return o
    sh=lambda x,d: x if x==INF else x+d
    for j in range(1,k):
        if f[j-1]!=INF: continue
        L=f[:j-1]; R=f[j:]  # slots <j, >j ; all of R are INF (suffix)
        assert all(x==INF for x in R)
        if t=='D':
            o.append(tuple(min(x,j) for x in L)+(INF,)+R)
            o.append(tuple(min(x,j-1) for x in L)+R)
        else:
            o.append(tuple(min(x,j) for x in L)+(INF,INF)+R)
            o.append(tuple(min(x,j-1) for x in L)+(INF,)+R)
    if t=='U':
        o.append(tuple(min(x,k) for x in f)+(INF,))
        o.append(tuple(min(x,k-1) for x in f))
    return o
def run(step,w,v=None):
    v=v or Counter({():1})
    for t in w:
        r=Counter()
        for s,m in v.items():
            for x in step(s,t): r[x]+=m
        v=r
    return v
if __name__=='__main__':
    for n in range(1,8):
        A={''.join(w):run(stepA,w)['E'] for w in product('MDU',repeat=n)}
        B={''.join(w):run(stepB,w)['E'] for w in product('MDU',repeat=n)}
        print(n,sum(A.values()),sum(B.values()),A==B, len(set(A.values())))
