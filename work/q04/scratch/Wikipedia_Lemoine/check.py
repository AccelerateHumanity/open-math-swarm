import sympy
N=200000
from sympy import sieve
isp=bytearray(4*N*N//1 if False else 0)
M=N*N//4+10
import math
# sieve up to N for lemoine/sun; use sympy.isprime for pq
s=bytearray([1])*(N+1); s[0]=s[1]=0
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
P=[i for i in range(N+1) if s[i]]
def ext(n):
    for q in P:
        if 2*q>=n: break
        p=n-2*q
        if q==2 or p==2 or not s[p]: continue
        x=2+p*q; ok=False; a=0
        while 2**a<x:
            r=x-2**a
            if r>2 and sympy.isprime(r): ok=True;break
            a+=1
        if not ok: continue
        y=2*p+q; b=0
        while 2**b<y:
            r=y-2**b
            if r>2 and s[r]: return True
            b+=1
    return False
bad=[]
for n in range(9,20001,2):
    if not ext(n): bad.append(n)
print("ext fails up to 20001:",bad)
for n in range(7,N+1,2):
    if not any(s[n-2*q] for q in P if 2*q<n): print("lemoine fail",n)
for n in range(5,N+1,2):
    m=1;f=False
    while m*(m+1)<n:
        if s[n-m*(m+1)]: f=True;break
        m+=1
    if not f: print("sun fail",n)
print("done")
