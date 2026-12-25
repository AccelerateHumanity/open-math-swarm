import math
N=20000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for m in range(p,N+1,p): phi[m]-=phi[m]//p
sig=[0]*(N+1)
for d in range(1,N+1):
    for m in range(d,N+1,d): sig[m]+=d
sq=lambda x: math.isqrt(x)**2==x
def tri(x):
    m=math.isqrt(x); 
    while m*(m+1)>x: m-=1
    return m*(m+1)==x
f1=[];f2=[];f3=[];f4=[];f5=[];f6=[]
for n in range(1,N+1):
    c=0
    for k in range(1,n):
        if sq(k*phi[n-k]+1):
            c+=1
            if c>1: break
    if c==0: f1.append(n)
    if c==1: f2.append(n)
    if not any(sq(k+phi[n-k]) for k in range(1,n)): f3.append(n)
    if not any(sq(sig[k]+phi[n-k]) for k in range(1,n)): f4.append(n)
    if not any(sq(phi[k]*phi[n-k]+1) for k in range(1,n)): f5.append(n)
    if not any(tri(phi[k]+phi[n-k]) for k in range(1,n)): f6.append(n)
print(f1);print(f2);print(f3);print(f4);print(f5);print(f6)
