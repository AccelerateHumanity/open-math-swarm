# naive: largest zero-sum free subset size, checked by subset enumeration (no sum-set tricks)
import itertools,subprocess,sys
from groups import groups
def els(g): return list(itertools.product(*[range(m) for m in g]))
def zsf(A,g):
    for r in range(1,len(A)+1):
        for c in itertools.combinations(A,r):
            if all(sum(x[i] for x in c)%g[i]==0 for i in range(len(g))): return False
    return True
def mx(g):
    E=[e for e in els(g) if any(e)]; best=0
    def rec(cur,start):
        nonlocal best; best=max(best,len(cur))
        for j in range(start,len(E)):
            if zsf(cur+[E[j]],g): rec(cur+[E[j]],j+1)
    rec([],0); return best
for n in range(2,int(sys.argv[1])+1):
    for g in groups(n):
        m=mx(g)
        r=[('FOUND' in subprocess.run(['./zs',str(k)]+[str(x) for x in g],capture_output=True,text=True).stdout) for k in (m,m+1)]
        print(n,g,m,'agree' if r==[True,False] else 'MISMATCH',flush=True)
