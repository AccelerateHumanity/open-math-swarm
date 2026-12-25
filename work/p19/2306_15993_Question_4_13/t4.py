from lib import *
import sys,time
random.seed(11)
# seed domain of size 21 (found by random search); look also for the size-20 ones by local reshuffle
def norm(D):
    r=min(D); 
    best=None
    for g in D:
        inv={x:i for i,x in enumerate(g)}
        e=tuple(sorted(tuple(inv[x] for x in p) for p in D))
        if best is None or e<best: best=e
    return best
s21=[(2,0,3,5,4,1),(2,0,4,5,3,1),(2,0,5,3,4,1),(2,0,5,4,3,1),(2,5,0,3,4,1),(2,5,0,4,3,1),(2,5,4,0,3,1),(2,5,4,3,0,1),(2,5,4,3,1,0),(5,0,1,3,4,2),(5,0,2,3,4,1),(5,0,2,4,3,1),(5,0,3,1,4,2),(5,0,3,2,4,1),(5,0,3,4,1,2),(5,0,3,4,2,1),(5,2,0,3,4,1),(5,2,0,4,3,1),(5,2,4,0,3,1),(5,2,4,3,0,1),(5,2,4,3,1,0)]
assert is_maximal(s21,6)
pool={norm(s21)}
def greedy(D,n):
    D=set(D)
    while True:
        C=addable_closure(D,n)-D
        if not C: return D
        D.add(random.choice(sorted(C)))
# neighbours: drop a few orders and re-extend
t0=time.time()
while time.time()-t0<40:
    D=set(random.choice(sorted(pool)))
    E=set(random.sample(sorted(D),len(D)-random.randint(3,9)))
    F=greedy(E,6)
    if len(F)<=23 and missing(F,6) and connected(F): pool.add(norm(F))
print([len(D) for D in pool])
def step(pool,n,keep):
    new=set()
    for D in pool:
        for a in range(n):
            for s,v in cells(D,a).items():
                if len(v)>1: continue
                F=greedy(clone(D,a,n,s,1),n+1)
                if missing(F,n+1) and connected(F): new.add(norm(F))
    r=sorted(new,key=len); return r[:keep],[len(x) for x in r]
P=sorted(pool,key=len)
for n in range(6,10):
    P,l=step(P,n,int(sys.argv[1])); N=n+1
    from collections import Counter
    print(N,'target',N*(N-1)//2+1,sorted(Counter(l).items())[:8],flush=True)
    for D in P:
        if len(D)<=N*(N-1)//2+1:
            assert is_maximal(D,N); print('  HIT',N,len(D),missing(D,N),["".join(map(str,p)) for p in D],flush=True); break
