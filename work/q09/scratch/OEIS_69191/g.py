from flint import fmpz_mat,fmpq,fmpz_poly,nmod_mat,nmod_poly
from sympy import isprime
import time
n=818
M=[[int(isprime(i+j)) for j in range(1,n+1)] for i in range(1,n+1)]
t=time.time();f=fmpz_mat(M).charpoly();print("charpoly",time.time()-t,flush=True)
c=[int(x) for x in f.coeffs()];print("maxbits",max(abs(x) for x in c).bit_length(),flush=True)
g=fmpz_poly([(-x if i%2 else x) for i,x in enumerate(c)])
print("deg gcd f(x),f(-x) over Z:",f.gcd(g).degree(),flush=True)
def root(lo,hi):
    lo=fmpq(lo);hi=fmpq(hi);slo=f(lo).sign() if hasattr(f(lo),'sign') else None
    flo=f(lo);fhi=f(hi);assert (flo>0)!=(fhi>0),(lo,hi)
    for _ in range(80):
        m=(lo+hi)/2;fm=f(m)
        if (fm>0)==(flo>0): lo=m
        else: hi=m
    return lo,hi
a=fmpq(1074015519,10**8)
lo,hi=root(a-fmpq(1,10**6),a+fmpq(1,10**6));print("pos root in",float(lo),"width",float(hi-lo))
lo2,hi2=root(-a-fmpq(1,10**6),-a+fmpq(1,10**6));print("neg root in",float(lo2))
print("|neg|-pos approx", float((-hi2)-hi), float((-lo2)-lo))
