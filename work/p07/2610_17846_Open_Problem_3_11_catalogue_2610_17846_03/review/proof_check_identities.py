"""Exact check of the lattice identities behind Lemma 2 (pointwise in R, hence in any product of copies of R),
and of Lemma 2 itself, the splitting of [0,te], and the bound 'key', on a grid of integers.
In R an element of U with u^d=0 is: u in [0, min(x,y)] if d=0, and u=0 if d>0."""
import random
N=9; cnt=0
for x in range(N):
  for y in range(N):
    p=max(x-y,0); q=max(y-x,0); d=p+q; s=max(x,y); i=min(x,y)
    assert min(p,q)==0
    U=lambda a:[u for u in range(a+1) if min(u,d)==0]
    assert U(x)==U(y)==U(s)==U(i)
    for n in range(N+2):
      np,nq=n*p,n*q
      assert min(s,np)==min(x,np) and min(i,np)==min(y,np)
      assert min(s,nq)==min(y,nq) and min(i,nq)==min(x,nq)
      for a in (x,y,s,i):
        assert min(a,n*d)==min(a,np)+min(a,nq)
        assert n*min(a-min(a,n*d),d)<=a      # Lemma 1, step v^d=0
        for u in U(a):
          t=(min(a,np),min(a,nq),u)
          assert sum(v>0 for v in t)<=1 and sum(t)<=a; cnt+=1
    for a in (x,y,s,i): # sup of the net is a
      assert max(min(a,n*d)+u for n in range(N+2) for u in U(a))==a
# Lemma 2 for random nonlinear orthogonally additive maps on R^4: T(x)=sum f_k(x_k), f_k(0)=0
R=random.Random(1)
for _ in range(20000):
  f=[[0]+[R.randint(-99,99) for _ in range(9)] for _ in range(4)]
  T=lambda z:sum(f[k][z[k]] for k in range(4))
  x=[R.randint(0,9) for _ in range(4)]; y=[R.randint(0,9) for _ in range(4)]
  assert T(list(map(max,x,y)))+T(list(map(min,x,y)))==T(x)+T(y)
print("ok",cnt)
