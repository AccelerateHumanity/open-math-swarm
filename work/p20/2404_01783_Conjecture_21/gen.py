# generates exact rational test points for 6<=n<=44 (Lean table); every point is verified exactly here too
from fractions import Fraction as F
from math import *
def eul(n):
    a=[1]
    for m in range(1,n):
        a=[(k+1)*(a[k] if k<len(a) else 0)+((m+1-k)*a[k-1] if k else 0) for k in range(m+1)]
    return a
out=[]
for n in range(6,45):
    A=eul(n); row=[]; prev=F(0)
    for k in range(2,(n+1)//2+1):
        th=k*pi/(n+1); x=exp(-pi/tan(th)) if 2*k<n+1 else .97
        up=exp(-pi/tan(th+pi/(n+1))) if 2*(k+1)<n+1 else (.97 if 2*k<n+1 else 1)
        dn=exp(-pi/tan(th-pi/(n+1)))
        gap=min(up-x,x-dn)/2 if 2*k<n+1 else .03
        def ok(f):
            a,b=f.numerator,f.denominator
            return abs(f-x)<gap and prev<f<1 and (-1)**(k-1)*sum(c*(-a)**j*b**(n-1-j) for j,c in enumerate(A))>(a+b)**(n-1)
        for e in range(1,200):
            f=F(x).limit_denominator(max(1,int(e/x/2)))
            if ok(f): break
        else: raise SystemExit((n,k))
        row.append(f); prev=f
    out.append("  | %d => [%s]"%(n,", ".join("(%d, %d)"%(f.numerator,f.denominator) for f in row)))
print("\n".join(out))
