import sys
exec(open('/home/user/open-math-swarm/work/p02/scratch/c064/jack.py').read().split("N=int(sys.argv[1])")[0])
from sympy import Rational
cases=[((3,1,1),(4,1),Rational(-1,1)),((2,1,1,1),(3,1,1),Rational(-1,1)),((4,1,1),(5,1),-1)]
for l1,l2,v in cases:
    n=sum(l1)
    for m1 in range(1,n):
        for mu in parts(m1):
            for nu in parts(n-m1):
                if mu<nu: continue
                g1=G(mu,nu,l1); g2=G(mu,nu,l2)
                d1=g1.numer.as_expr().subs('a',v); d2=g2.numer.as_expr().subs('a',v)
                if d1!=d2: print("FAIL",mu,nu,l1,l2,"alpha=",v,d1,d2,flush=True)
print("done")
