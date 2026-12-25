# Families: for each small a (3..14) one family (m, v, primes per k, c, L) with u = c*b % L valid for b >= L.
from math import gcd, prod
from sympy.ntheory.modular import crt
FAM={3:(4,2,(11,2,5,2)),4:(4,2,(7,2,3,2)),5:(5,0,(2,3,2,5,2)),6:(4,4,(11,2,5,2)),
     7:(5,0,(2,3,2,7,2)),8:(4,4,(7,2,3,2)),9:(4,6,(3,2,5,2)),10:(5,0,(2,3,2,5,2)),
     11:(5,0,(2,3,2,11,2)),12:(5,6,(2,7,2,3,2)),13:(4,9,(2,5,2,3)),14:(4,12,(2,5,2,3))}
def famdata(a):
    m,v,ps=FAM[a]; cls={}
    for k,p in enumerate(ps): cls.setdefault(p,k)
    L=prod(cls); c=int(crt(list(cls),[(-k)%p for p,k in cls.items()])[0])
    return m,v,ps,c,L
def nonrep(a,b,n):
    for x in range(n//a+1):
        r=n-a*x
        if r%b==0 and gcd(x,r//b)==1: return False
    return True
def witness_check(a,b,m,u,v,ds=None):
    assert u<b and v<a
    n=(m-1)*a*b+a*u+b*v
    for k in range(m):
        x=u+k*b; y=v+(m-1-k)*a
        if gcd(x,y)==1: return None
        if ds: assert x%ds[k]==0 and y%ds[k]==0
    return n
if __name__=="__main__":
    for a in FAM: print(a,famdata(a))
