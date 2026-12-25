# exact-integer check for alpha = (a+c*sqrt d)/b in (0,1): the proof's construction gives n with f(n)=1
from math import isqrt
from fractions import Fraction as F
def fl(a,c,d,b):          # floor((a+c sqrt d)/b), b>0
    s=isqrt(c*c*d); r=s if c>=0 else (-s if s*s==c*c*d else -s-1)
    return (a+r)//b
cnt=0; worst=0
for d in range(2,40):
  if isqrt(d)**2==d: continue
  for b in range(1,9):
    for c in (1,-1):
      for a in range(-60,61):
        if fl(a,c,d,b)!=0: continue
        # beta=1/alpha = b(a-c sqrt d)/(a^2-d)
        def norm(A,C,B): return (A,C,B) if B>0 else (-A,-C,-B)
        A,C,B=norm(b*a,-b*c,a*a-d)
        A2,C2,B2=A*A+C*C*d,2*A*C,B*B
        k=1
        while True:
          m=fl(A*k,C*k,d,B); n=-fl(-A2*k,-C2*k,d,B2)
          # n < beta(m+1)  <=>  floor(beta(m+1)) >= n  (n integer, beta irrational)
          if fl(A*(m+1),C*(m+1),d,B)>=n: break
          k+=1
        al=fl(a*n,c*n,d,b); f=fl((a*a+d)*n,2*a*c*n,d,b*b)-fl(a*al,c*al,d,b)
        assert f==1 and al==m
        # (k is the least successful one; check minimality of n directly for small n)
        if n<4000:
          for j in range(1,n):
            al=fl(a*j,c*j,d,b)
            assert fl((a*a+d)*j,2*a*c*j,d,b*b)-fl(a*al,c*al,d,b)==0
        cnt+=1; worst=max(worst,n)
print(cnt,"quadratic irrationals checked; largest least n =",worst)
