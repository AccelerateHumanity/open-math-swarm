from math import gcd
def rep(n,a,b):
    for y in range(n//b+1):
        r=n-b*y
        if r%a==0 and gcd(r//a,y)==1: return True
    return False
for cls in ['oo','eo']:
  pairs=[(a,b) for a in range(3,45) for b in range(3,90) if gcd(a,b)==1 and ((a%2,b%2)==((1,1) if cls=='oo' else (0,1)))]
  for C in (4,5,6,8):
    for A in range(-12,13):
      for B in range(-12,13):
        if all(C*a*b+A*a+B*b>=4*(a*b-a-b) and not rep(C*a*b+A*a+B*b,a,b) for a,b in pairs): print(cls,C,A,B)
