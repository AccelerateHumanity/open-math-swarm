import itertools
from collections import Counter
from fs_lib import chi, booldist
from fs2 import EFS2, boolE
def contains_last(w,p):
    k=len(p); n=len(w)
    for c in itertools.combinations(range(n-1),k-1):
        idx=c+(n-1,)
        if all((w[idx[a]]<w[idx[b]])==(p[a]<p[b]) for a in range(k) for b in range(a+1,k)): return True
    return False
L=[(1,)]
for n in range(2,12):
    L=[tuple(x+(x>=v) for x in w)+(v,) for w in L for v in range(1,n+1)]
    L=[w for w in L if not contains_last(w,(3,2,1)) and not contains_last(w,(3,4,1,2))]
    D=Counter(chi(w) for w in L)
    print(n,len(L),D==booldist(n),float(EFS2(D))-n,boolE(n),flush=True)
