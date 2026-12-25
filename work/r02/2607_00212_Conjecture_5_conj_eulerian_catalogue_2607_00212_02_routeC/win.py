import itertools
from arc import *
def mk(k,f,perm):
    L=[(j,(1,1)) for j in range(k-1)]
    pts=[(k-1,(k-1)%3)]+[(j,(j+f[j])%3) for j in perm]
    for q in range(len(pts)):
        nx=pts[q+1][1] if q+1<len(pts) else 2
        L.append((pts[q][0],((nx-pts[q][1])%3,0)))
    return tuple(L)
if __name__=="__main__":
  for k in (3,4,5,6):
      c={};ex=[]
      for f in itertools.product(range(3),repeat=k):
          for p in itertools.permutations(range(k)):
              r=wins(mk(k,f,p),6 if k<6 else 4); c[r]=c.get(r,0)+1
              if r is None: ex.append((f,p))
              if r==0: break
      print(k,c,len(ex),ex[:12],flush=True)
