import sys
from math import gcd
N=int(sys.argv[1])
p=[0]*(N+1);p[0]=1
pent=[]
k=1
while True:
    a=k*(3*k-1)//2
    if a>N: break
    s=1 if k%2 else -1
    pent.append((a,s)); b=k*(3*k+1)//2
    if b<=N: pent.append((b,s))
    k+=1
for n in range(1,N+1):
    t=0
    for a,s in pent:
        if a>n: break
        t+= s*p[n-a]
    p[n]=t
sol=[]
f=1
for n in range(1,N+1):
    f*=n
    # divide out primes <=n from p[n]
    x=p[n]
    g=gcd(x,f)
    while g>1:
        x//=g; g=gcd(x,g)
    if x==1: sol.append(n)
print(sol)
