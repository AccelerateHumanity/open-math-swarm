# Independent Python check (pure brute force over x) of the key facts.
from math import gcd
def rep(n,a,b):
    return any((n-a*x)%b==0 and gcd(x,(n-a*x)//b)==1 for x in range(n//a+1))
def g_small(a,b,U):  # largest non-representable n <= U
    return max(n for n in range(U+1) if not rep(n,a,b))
assert g_small(5,7,2000)==156          # paper: g(5,7)=156
assert g_small(2,9,500)==4*9-2         # paper Prop 5.2
a=2*3*7*11*13*17*19
assert a==1939938 and gcd(a,5)==1
c=next(m for m in range(6,10**6) if gcd(m,a)==1); assert c==23
assert not rep(148826202,a,5)
assert not rep(895859370,a,23)
# the 77 / 462 candidate x's and their gcds, for the record
print("c(a,5) =",c, " ratio >=", 895859370/148826202, " 5*g5 =",5*148826202)
