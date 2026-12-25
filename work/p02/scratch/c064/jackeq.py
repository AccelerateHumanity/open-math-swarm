import sys
sys.argv=['x','1']
exec(open('/home/user/open-math-swarm/work/p02/scratch/c064/jack.py').read().split("N=int(sys.argv[1])")[0])
from sympy import Rational
for n in range(2,8):
    J,_=jacks(n); eq=neq=0; ex=[]
    for lam in parts(n):
        for (l2,arm,leg,b) in pivots(lam):
            v=Rational(-leg,arm+1)
            d=[ (J[lam].get(r,K(0))-J[l2].get(r,K(0))) for r in set(J[lam])|set(J[l2])]
            z0=all(x.numer.as_expr().subs('a',v)==0 for x in d)
            if z0: eq+=1
            else: neq+=1; ex.append((lam,l2,b))
    print(n,"J equal at alpha0:",eq,"not:",neq,ex[:4],flush=True)
