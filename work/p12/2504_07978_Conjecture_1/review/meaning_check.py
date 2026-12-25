# Independent exact check of S_p^(k) = sum 1/(m i + n)^k over 1<=n,m<=p-1, p not| n^2+m^2
from fractions import Fraction
def S(p,k):
    re=Fraction(0); im=Fraction(0)
    for n in range(1,p):
        for m in range(1,p):
            N=n*n+m*m
            if N%p==0: continue
            a,b=1,0
            for _ in range(k):  # (n - m i)^k
                a,b=a*n+b*m, b*n-a*m
            re+=Fraction(a,N**k); im+=Fraction(b,N**k)
    return re,im
def v(q,p):
    if q==0: return 99
    x=q.numerator; c=0
    while x%p==0: x//=p; c+=1
    y=q.denominator; 
    while y%p==0: y//=p; c-=1
    return c
def m(k): return {1:4,2:3,3:2,0:1}[k%4]
for p,k in [(19,36),(23,1),(23,5),(19,33),(23,41),(29,28),(23,44)]:
    re,im=S(p,k); val=min(v(re,p),v(im,p))
    print(p,k,"v_p(S)=",val,"m(k)=",m(k),"holds" if val>=m(k) else "FAILS")
