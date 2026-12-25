# Checks for: E_n, O_n = (A_n(t) +- (1-t)^(n-1))/2 real-rooted for n>=6, not n=5.
from itertools import permutations
from fractions import Fraction as F
from math import *
def eul(n):
    a=[1]
    for m in range(1,n):
        a=[(k+1)*(a[k] if k<len(a) else 0)+((m+1-k)*a[k-1] if k else 0) for k in range(m+1)]
    return a
def h(A,a,b):  # b^(n-1) A(-a/b)
    d=len(A)-1; return sum(c*(-a)**j*b**(d-j) for j,c in enumerate(A))
# brute force: Mantaci + recurrence
for n in range(1,9):
    ev=[0]*n; od=[0]*n
    for p in permutations(range(n)):
        e=sum(p[i]>i for i in range(n)); s=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2
        (od if s else ev)[e]+=1
    assert [x+y for x,y in zip(ev,od)]==eul(n)
    assert [x-y for x,y in zip(ev,od)]==[(-1)**k*comb(n-1,k) for k in range(n)]
    print(n,ev,od)
# test points theta=(k pi - pi/6)/(n+1), x=exp(-pi cot theta): exact sign test
def pts(n,B=1000):
    r=[]
    for k in range(2,(n+1)//2+1):
        th=(k*pi-pi/6)/(n+1); x=exp(-pi/tan(th)); r.append(F(x).limit_denominator(B if x>1e-2 else int(B/x)))
    return r
for sh in (0,1):
  for n in range(5,61):
    A=eul(n); ok=True; m=9e9
    for i,k in enumerate(range(2,(n+1)//2+1)):
        th=(k*pi-sh*pi/6)/(n+1); x=F(exp(-pi/tan(th))) if th<pi/2 else F(1)
        a,b=x.numerator,x.denominator
        v=F((-1)**(k-1)*h(A,a,b),(a+b)**(n-1)); m=min(m,float(v))
    if n<12 or m<=1: print("shift",sh,"n",n,"min signed R",m)
# proof inequalities for large n
for n in range(15,400):
    p=n+1
    for k in range(2,p//2+1):
        if 4*k*k<=p:
            assert (1-1/k**2)**(n/2)<0.25
        else:
            th=(k*pi-pi/6)/p; T=sum((1+4*m*(m+1)*sin(th)**2)**(-p/2) for m in range(1,300))
            assert T<=1/(2*p*sin(th)**2)<=.6
    if n in range(28,50): print(n, log(2.1)+lgamma(p)-p/2*log(4.77*p+9.87))
