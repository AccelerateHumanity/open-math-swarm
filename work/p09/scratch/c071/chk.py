import functools,sys
sys.setrecursionlimit(10**6)
N=22;P=set()
for x in range(1,N):
  for y in range(0,x+1):
    for z in range(0,y+1):
      mv=[(k,min(y,k),min(z,k)) for k in range(1,x)]+[(x,k,min(z,k)) for k in range(0,y)]+[(x,y,k) for k in range(0,z)]
      if not any(m in P for m in mv): P.add((x,y,z))
print([p for p in sorted(P) if p[0]==p[1]>p[2]]); print([p for p in sorted(P) if p[0]>p[1]==p[2]>0])
