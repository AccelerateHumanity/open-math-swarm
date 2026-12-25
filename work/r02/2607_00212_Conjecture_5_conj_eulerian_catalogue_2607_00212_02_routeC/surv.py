import itertools
from arc import *
def mk(D,f,perm):
    L=[(j,(1,1)) for j in range(D)]
    pts=[(0,D%3)]+[(j,(j+f[j-1])%3) for j in perm]
    for q in range(len(pts)):
        nx=pts[q+1][1] if q+1<len(pts) else 2
        L.append((pts[q][0],((nx-pts[q][1])%3,0)))
    return tuple(L)
if __name__=="__main__":
  for D in (4,5):
      for f in itertools.product(range(3),repeat=D-1):
          for p in itertools.permutations(range(1,D)):
              if wins(mk(D,f,p),7) is None: print(D,f,p)
  # w-reroute only
  for D in range(3,14):
      s=0;ex=[]
      def ok(a):
          return not any(a[i]==a[i+1]!=1 for i in range(len(a)-1)) and not any(a[i]==0 and a[i+2]==2 for i in range(len(a)-2))
      st=[()]
      ends=(D%3,(2-D)%3)
      c0=D+2
      res=[]
      def go(f):
          j=len(f)
          if j>=2:
              a=f[-3:]; 
              if not ok(a): return
              m=[(c0+i-f[i])%3 for i in range(max(0,j-3),j)]
              if not ok(m): return
          if j==D:
              f=f+(ends[1],)
              if ok(f[-3:]) and ok([(c0+i-f[i])%3 for i in range(D-2,D+1)]): res.append(f)
              return
          for x in range(3): go(f+(x,))
      go((ends[0],))
      print(D,len(res),res[:4])
