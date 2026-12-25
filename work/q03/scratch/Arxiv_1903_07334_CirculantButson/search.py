# exact search for circulant BH(n,h), small n,h, with n not dividing h^2 (integer arithmetic mod cyclotomic polynomial)
import itertools,sys
from sympy import cyclotomic_poly,Poly,symbols
x=symbols('x')
def red(h):
    P=Poly(cyclotomic_poly(h,x),x);R=[]
    for k in range(h):
        c=Poly(x**k,x).rem(P).all_coeffs()[::-1];R.append(tuple(int(a) for a in c)+(0,)*(P.degree()-len(c)))
    return R
for n in range(2,10):
  for h in range(2,13):
    if n%4!=2 and h*h%n==0 or (n%4==2 and h*h%n==0 and h%4==0): continue
    if h**(n-1)>3e6: continue
    R=red(h);d=len(R[0]);cnt=0;ex=None
    for t in itertools.product(range(h),repeat=n-1):
        v=(0,)+t;ok=True
        for s in range(1,n//2+1):
            L=[R[(v[(i+s)%n]-v[i])%h] for i in range(n)]
            if any(sum(r[j] for r in L) for j in range(d)): ok=False;break
        if ok: cnt+=1;ex=ex or v
    print(n,h,cnt,ex,flush=True)
