import itertools,sys,arc,win3
def mk(M,D,k,f,perm):  # exact positions 0..k (k<D) or full arc when D==k+1
    g=(1,1) if D==k+1 else ((D-k)%3,0)
    L=[(j,(1,1)) for j in range(k)]+[(k,g)]
    pts=[(0,D%3)]+[(j,(j+f[j-1])%3) for j in perm]
    for q in range(len(pts)):
        nx=pts[q+1][1] if q+1<len(pts) else M
        L.append((pts[q][0],((nx-pts[q][1])%3,0)))
    return tuple(L)
for M in (1,2):
  win3.M=M; win3.win.cache_clear()
  for (D,k) in [(3,2)]+[(30+r,k) for k in (2,3,4,5) for r in (0,1,2)]:
    c={};ex=[]
    for f in itertools.product(range(3),repeat=k):
      for p in itertools.permutations(range(1,k+1)):
        r=arc.wins(mk(M,D,k,f,p),3); c[r]=c.get(r,0)+1
        if r is None: ex.append((f,p))
    print('m',M,'D',D if D<30 else 'any=%d mod 3'%(D-30),'k',k,c,ex[:6],flush=True)
