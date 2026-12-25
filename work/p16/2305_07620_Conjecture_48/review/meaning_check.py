# Independent check; cyclotomic polynomials from x^n-1 = prod_{d|n} Phi_d by exact division.
from functools import lru_cache
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def div(a,b):
    a=a[:];q=[0]*(len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=a[i+len(b)-1]
        for j,y in enumerate(b): a[i+j]-=q[i]*y
    return q, not any(a)
@lru_cache(None)
def phi(n):
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            p,ok=div(p,list(phi(d))); assert ok
    return tuple(p)
f=[1]
for n,e in ((4,8),(9,7),(30,2)):
    for _ in range(e): f=mul(f,list(phi(n)))
d=len(f)-1
print("degree",d,"f(1)",sum(f),"palindromic",f==f[::-1],"min coeff",min(f))
print(f[:d//2+1])
print("strictly increasing to middle",all(f[i]<f[i+1] for i in range(d//2)),"strictly decreasing after",all(f[i]>f[i+1] for i in range(d//2,d)))
# Phi_n | f forces phi(n) <= 74; phi(n) >= sqrt(n/2) gives n <= 2*74^2 = 10952
def tot(n):
    r=m=n;p=2
    while p*p<=m:
        if m%p==0:
            while m%p==0:m//=p
            r-=r//p
        p+=1
    return r-r//m if m>1 else r
c=[n for n in range(1,2*d*d+1) if tot(n)<=d]
print("indices with Phi_n | f:",[n for n in c if div(f,list(phi(n)))[1]],"of",len(c),"tested, largest",max(c))
