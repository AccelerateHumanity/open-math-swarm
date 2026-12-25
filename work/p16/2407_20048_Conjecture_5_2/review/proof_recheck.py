# Independent recheck for the PROOF review: direct simulation from the definitions, plus symbolic identities.
from math import gcd
import sympy as sp
def per(a,m):
    x,y=0,1%m; p=z=0; zs=[]
    while True:
        if x==0: zs.append(p)
        x,y=y,(a*y-x)%m; p+=1
        if (x,y)==(0,1%m): return p,zs
A=40; N=100; bad={}; npairs=0
for a in range(-A,A+1):
    T={}
    def g(m):
        if m not in T: T[m]=per(a,m)
        return T[m]
    for m in range(2,N):
        p,z=g(m)
        assert z in ([0],[0,p//2]) and (len(z)==1 or p%2==0)
        if a%2 or m%2: assert (len(z)==1)==(p%2==1)
    first=None
    for m in range(2,N):
        for n in range(m,N):
            L=m*n//gcd(m,n); npairs+=1
            pm,pn,pL=g(m)[0],g(n)[0],g(L)[0]
            assert pL==pm*pn//gcd(pm,pn)
            exp=1 if len(g(m)[1])==len(g(n)[1])==1 else 2
            if len(g(L)[1])!=exp:
                assert a%2==0 and not(m%2 and n%2)
                if first is None: first=(m,n)
    if first: bad[a]=first
assert set(bad)=={a for a in range(-A,A+1) if a%2==0 and a not in(0,2)}
print("pairs",npairs,"failing a -> first pair",bad)
for a in range(-2000,2001,2):
    if a in(0,2): continue
    n=abs(a-1); assert per(a,2)==(2,[0]) and per(a,n)==(6,[0,3]) and per(a,2*n)==(6,[0])
print("family ok for all even a, |a|<=2000, a not 0,2")
print("a=4:",[(m,per(4,m)) for m in(2,3,6)]," a=-2,m=3:",per(-2,3))
a,x,y,d,c=sp.symbols('a x y d c')
U=[0,1]
for i in range(8): U.append(sp.expand(a*U[-1]-U[-2]))
Z=lambda e: sp.expand(e)==0
assert Z(U[6]-a*(a-1)*(a+1)*(a**2-3)) and Z(U[7]-1-(a-1)*(a+1)*(a**4-4*a**2+2))
assert Z(U[4]+1-(a-1)*(a**2+a-1)) and Z(U[3]-(a-1)*(a+1))
P=x*(2*y-a*x); Q=y**2-x**2-1; I=y**2-a*x*y+x**2-1
assert Z(y*P-x*Q-x*I-2*x) and Z(x*P+(y-a*x)*Q-y*I-a*x)
print("identities ok")
