# for each small a, find m and assignment k->p such that v in [0,a) exists
import itertools
from math import prod
PR=[2,3,5,7,11,13]
def find(a,m):
    best=None
    for ps in itertools.product(PR,repeat=m):
        # each prime's k-set in one class mod p
        ok=True; cls={}
        for k,p in enumerate(ps):
            if p in cls and (k-cls[p])%p: ok=False;break
            cls.setdefault(p,k)
        if not ok: continue
        M=prod(cls)
        if best and M>=best[0]: continue
        # v congruences
        for v in range(a):
            if all((v+(m-1-k)*a)%p==0 for p,k in cls.items()):
                best=(M,ps,v);break
    return best
for a in range(3,40):
    print(a,[ (m,find(a,m)) for m in (4,5)])
