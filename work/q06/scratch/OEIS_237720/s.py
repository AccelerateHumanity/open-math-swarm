from math import isqrt
N=10**6
s=bytearray([1])*(N+1);s[0]=s[1]=0
for i in range(2,isqrt(N)+1):
    if s[i]: s[i*i::i]=bytearray(len(range(i*i,N+1,i)))
P=[p for p in range(N+1) if s[p]]
ones=[];zeros=[]
import bisect
for n in range(0,200001):
    m=(n+1)//2; c=0
    for p in P:
        if p>m: break
        if s[isqrt(n-p)]: c+=1
    if c==1: ones.append(n)
    if c==0 and n>5: zeros.append(n)
print(ones[:40], zeros[:10])
# conj3
bad=[]
for n in range(3,10**6):
    ok=False
    for p in P:
        if p>=n: break
        if s[isqrt(n+p)]: ok=True;break
    if not ok: bad.append(n)
print("conj3 bad",bad[:10])
