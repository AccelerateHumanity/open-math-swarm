from math import gcd
N=200000
a=[0,1,2,3];used={1,2,3};low=4
for n in range(4,N+1):
    while low in used: low+=1
    m=low
    while not (m not in used and gcd(m,a[-2])>1 and gcd(m,a[-1])==1): m+=1
    a.append(m);used.add(m)
c=0
for k in range(1,N+1):
    if a[k]<=k:c+=1
    if k in (10**3,10**4,10**5,N): print(k,c/k)
