# The exceptional case of the Walker / Sun-Yuan theorem (arXiv:2210.12576, Thm 3.2(ii)) for k=p, l=3:
# eps^3 has sqrt(l)-coordinate y1*(4*l*y1^2+3). With l=3 and y1=3^t: is 12*y1^2+3 ever a power of 3?
from sympy import symbols, expand
k,l,x,y=symbols('k l x y')
c=3*k*x**2*y+l*y**3
assert expand(c-y*(4*l*y**2+3)-3*y*(k*x**2-l*y**2-1))==0
def pow3(n):
    while n%3==0: n//=3
    return n==1
assert not any(pow3(12*9**t+3) for t in range(2000))
print("eps^3 never gives a power of 3 (t<2000); in general 1+4*9^t is 5 or = 1 mod 3 and > 1")
