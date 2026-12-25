import numpy as np
N=40000
M=N*N//4+10
# sieve totient up to M is too big; compute phi(k(n-k)) via phi(k)phi(n-k)g/phi(g)
L=N+1
phi=np.arange(L)
for p in range(2,L):
    if phi[p]==p:
        phi[p::p]-=phi[p::p]//p
import math
def isprime(x):
    if x<2: return False
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if x%a==0: return x==a
    d=x-1;r=0
    while d%2==0: d//=2;r+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        y=pow(a,d,x)
        if y in (1,x-1): continue
        for _ in range(r-1):
            y=y*y%x
            if y==x-1: break
        else: return False
    return True
P=4*10**7
s=np.ones(P,bool);s[:2]=False
for i in range(2,int(P**.5)+1):
    if s[i]: s[i*i::i]=False
def ip(x): return s[x] if x<P else isprime(x)
bad=[];mx=0
for n in range(6,N+1):
    ok=False
    for k in range(1,(n-1)//2+1):
        g=math.gcd(k,n-k)
        t=int(phi[k])*int(phi[n-k])*g//int(phi[g])
        if ip(t-1) and ip(t+1):
            ok=True; mx=max(mx,k); break
    if not ok: bad.append(n)
print("bad",bad,"maxfirstk",mx)
