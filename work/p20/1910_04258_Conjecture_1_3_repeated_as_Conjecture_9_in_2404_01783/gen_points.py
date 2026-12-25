"""Rational test points for 3 <= n < 50: verifies the signs exactly and prints the Lean lemmas."""
from fractions import Fraction as F
from math import comb, isqrt, log
import sys
def coeffs(n,e):
    h=(n+1)//2; v=[k**n+e*k**h for k in range(n+1)]
    return [sum((-1)**i*comb(n+1,i)*v[k-i] for i in range(k+1)) for k in range(n+1)]
def sgn(c,q):
    s=F(0)
    for x in reversed(c): s=s*(-q)+x
    return (s>0)-(s<0)
def simplest(a,b):
    # simplest fraction strictly between a<b
    fl=a.numerator//a.denominator
    if fl+1<b: return F(fl+1)
    # a>=fl, b<=fl+1
    if a==fl:
        k=(1/(b-fl)); m=k.numerator//k.denominator+1
        return fl+F(1,m)
    return fl+1/simplest(1/(b-fl),1/(a-fl))
def roots(c,lo,hi,N=6000):
    return None
def main(NN):
    from mpmath import mp,mpf,cot,pi,exp
    mp.dps=60
    for n in range(3,NN):
        h=(n+1)//2; cs=[coeffs(n,1),coeffs(n,-1)]
        def ok(j,q): return all(sgn(c,q)==(-1)**j for i,c in enumerate(cs) if not(i==1 and j==1))
        # initial points: cot points (with fallback scanning)
        prev=F(0); out=[]
        # sample grid in log-scale, find sign zones by scanning then simplify by bisection of zone
        # zone j: maximal interval where both signs are (-1)^j
        grid=[]
        x=-1.0*n*log(2)-3
        M=4000
        grid=[F(exp(mpf(x)*(1-mpf(i)/M))._mpf_[1]*F(2)**int(exp(mpf(x)*(1-mpf(i)/M))._mpf_[2])) for i in range(M)]
        grid=[g for g in grid if 0<g<1]
        j=1; i=0; zones={}
        for j in range(1,h+1):
            while i<len(grid) and not ok(j,grid[i]): i+=1
            assert i<len(grid),(n,j)
            a=i
            while i+1<len(grid) and ok(j,grid[i+1]): i+=1
            zones[j]=(grid[a],grid[i])
            i+=1
        for j in range(1,h+1):
            a,b=zones[j]
            q=simplest(a,b) if a<b else a
            assert prev<q<1 and ok(j,q),(n,j)
            out.append(q); prev=q
        print("lemma chk_%d : chk %d [%s] = true := by decide +kernel"%(n,n,", ".join("(%d, %d)"%(q.numerator,q.denominator) for q in out)))
        sys.stdout.flush()
main(int(sys.argv[1]))
