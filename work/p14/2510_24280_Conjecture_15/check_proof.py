# checks the structural formulas used in writeup.md for S={a,b}, a<b, and Conjecture 15 itself
from explore import run
import sys
M=int(sys.argv[1]);ROWS=int(sys.argv[2])
for b in range(2,M+1):
  for a in range(1,b):
    N=2*b*ROWS; d=b-a
    o1,o2,z,_=run(a,b,N)      # run asserts z = o1-o2
    for k in range(ROWS):
      for r in range(b):
        h=2*b*k+r; K=k*b
        if 2*a>b:
          assert o2[h]==K and K<=o1[h]<=K+r and (r<a or o1[h]==K+a)
          assert (o1[h+b],o2[h+b])==(K+b,o1[h])
          assert r+d>=b or o1[h]<=o1[h+d]+d
        else:
          p,q=o1[r],o2[r]
          assert q<=p<=q+a and p<=d
          assert (o1[h],o2[h])==(K+p,K+q) and (o1[h+b],o2[h+b])==(K+b+q,K+p)
print("ok, all pairs a<b<=",M,"heaps <",ROWS,"* 2b")
