# Independent checks: small solutions of x^m+y^m=2z^2, and G_n perfect powers.
from math import gcd,isqrt
def iroot(n,k):
    lo,hi=1,1<<(n.bit_length()//k+1)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**k<=n: lo=m
        else: hi=m-1
    return lo
for m in range(3,13):
    s=[]
    for x in range(1,301):
        for y in range(-x,x+1):
            if y and gcd(x,abs(y))==1:
                v=x**m+y**m
                if v>0 and v%2==0 and isqrt(v//2)**2==v//2: s.append((x,y,isqrt(v//2)))
    print("x^m+y^m=2z^2, |y|<=x<=300, m=",m,s[:8])
a,b=1,1;bad=[]
for n in range(1,1501):
    f2=a*a-(-1)**n
    assert f2%2==0 and isqrt(f2//2)**2==f2//2
    if a>1:
        for k in range(2,a.bit_length()+1):
            if all(k%q for q in range(2,isqrt(k)+1)) and iroot(a,k)**k==a: bad.append((n,k))
    a,b=b if n>0 else a,0
    # recompute by recurrence
    if n==1: p,c=1,3
    else: p,c=c,2*c+p
    a=c
print("perfect powers G_n,2<=n<=1500:",bad)
