import itertools,sys,arc,win2
from surv import mk
def mk2(D,k,f,perm):  # positions 0..k known, gap to D unknown, D residue
    L=[(j,(1,1)) for j in range(k)]+[(k,((D-k)%3,0))]
    pts=[(0,D%3)]+[(j,(j+f[j-1])%3) for j in perm]
    for q in range(len(pts)):
        nx=pts[q+1][1] if q+1<len(pts) else 2
        L.append((pts[q][0],((nx-pts[q][1])%3,0)))
    return tuple(L)
def run(name,gen,d):
    c={};ex=[]
    for x,L in gen:
        r=arc.wins(L,d); c[r]=c.get(r,0)+1
        if r is None: ex.append(x)
    print(name,c,len(ex),ex[:20],flush=True)
d=4
for D in (3,4,5,6):
    run(('D',D),(((f,p),mk(D,f,p)) for f in itertools.product(range(3),repeat=D-1) for p in itertools.permutations(range(1,D))),d)
for k in (2,3,4,5):
  for D in (0,1,2):
    run(('k',k,'Dmod3',D),(((f,p),mk2(D,k,f,p)) for f in itertools.product(range(3),repeat=k) for p in itertools.permutations(range(1,k+1))),d)
