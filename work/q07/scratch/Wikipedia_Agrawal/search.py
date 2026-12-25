# Search composite n, r coprime with n^2 != 1 mod r, for (X-1)^n == X^n-1 mod (n, X^r-1)
# (also report (X+2)^n == X^n+2). Kronecker-substitution polynomial arithmetic.
import sys
from math import gcd
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def polmulmod(a,b,r,n):
    c=[0]*r
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: c[(i+j)%r]+=x*y
    return [v%n for v in c]
def pack(a,B): 
    v=0
    for x in reversed(a): v=(v<<B)|x
    return v
def mul(a,b,r,n,B):
    p=pack(a,B)*pack(b,B); mask=(1<<B)-1
    c=[0]*(2*r)
    k=0
    while p:
        c[k]=p&mask; p>>=B; k+=1
    return [(c[i]+c[i+r])%n for i in range(r)]
def powmod(base,e,r,n):
    B=2*n.bit_length()+r.bit_length()+2
    res=[1]+[0]*(r-1); b=base[:]
    while e:
        if e&1: res=mul(res,b,r,n,B)
        b=mul(b,b,r,n,B); e>>=1
    return res
N=int(sys.argv[1]); R=int(sys.argv[2])
found=0
for n in range(4,N+1):
    if isprime(n): continue
    for r in range(2,R+1):
        if gcd(n,r)!=1 or (n*n)%r==1: continue
        base=[n-1,1]+[0]*(r-2)
        p=powmod(base,n,r,n)
        t=[0]*r; t[n%r]=(t[n%r]+1)%n; t[0]=(t[0]-1)%n
        if p==t:
            base2=[2%n,1]+[0]*(r-2); p2=powmod(base2,n,r,n)
            t2=[0]*r; t2[n%r]+=1; t2[0]=(t2[0]+2)%n
            print("COUNTEREXAMPLE",n,r,"popovych also:",p2==t2,flush=True); found+=1
print("done",N,R,"found",found)
