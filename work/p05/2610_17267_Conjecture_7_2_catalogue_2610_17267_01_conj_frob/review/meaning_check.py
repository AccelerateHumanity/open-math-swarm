# Compute g(a,b) under the Lean NonRep convention (x,y>=0, math.gcd(x,y)==1, gcd(x,0)=x)
# and compare with paper values: g(5,7)=156, g(2,b)=4b-2, g(1,b)=b-1 (b!=2), g(1,2)=0.
from math import gcd
def rep(a,b,n):
    for y in range(n//b+1):
        r=n-b*y
        if r%a==0 and gcd(r//a,y)==1: return True
    return False
def g(a,b,UB):
    for n in range(UB,-1,-1):
        if not rep(a,b,n): return n
    return -1
print("g(5,7)",g(5,7,2000))
print("g(2,b)",[(b,g(2,b,20*b),4*b-2) for b in (3,5,7,9,11)])
print("g(1,b)",[(b,g(1,b,50)) for b in (2,3,4,5)])
bad=[(a,b) for a in range(2,40) for b in range(a+1,40) if gcd(a,b)==1 and g(a,b,60*a*b)<4*(a*b-a-b)]
print("violations a<b<40:",bad)
