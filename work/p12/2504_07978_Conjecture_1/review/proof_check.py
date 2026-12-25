from fractions import Fraction
def gmul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def gpow(z,k):
    r=(1,0)
    for _ in range(k): r=gmul(r,z)
    return r
def exactS(p,k):
    # S = sum conj(x)^k / N^k, exact rationals
    re=Fraction(0); im=Fraction(0)
    for n in range(1,p):
        for m in range(1,p):
            N=n*n+m*m
            if N%p==0: continue
            c=gpow((n,-m),k); d=N**k
            re+=Fraction(c[0],d); im+=Fraction(c[1],d)
    return re,im
def v(q,p):
    if q==0: return 99
    a,b=q.numerator,q.denominator; e=0
    while a%p==0: a//=p; e+=1
    while b%p==0: b//=p; e-=1
    return e
def Tmod(p,k):
    a=b=0
    for n in range(1,p):
        for m in range(1,p):
            N=(n*n+m*m)%p
            if N==0: continue
            c=gpow((n,-m),k); w=pow(N,k*(p-2),p)
            a+=c[0]*w; b+=c[1]*w
    return a%p,b%p
re,im=exactS(19,36)
print("p=19 k=36 v(re),v(im):",v(re,19),v(im,19))
print("T mod 19:",Tmod(19,36))
# S mod p directly, as Fraction reduced
print("re mod19", re.numerator*pow(re.denominator,-1,19)%19, "im mod19", im.numerator*pow(im.denominator,-1,19)%19)
# family k=p^2-1
for p in [19,23,29,31,37,41,43]:
    k=p*p-1
    print(p,k,Tmod(p,k), "expected", 1 if p%4==3 else 3)
    if p%4==1: print("  k=p-1",Tmod(p,p-1))
