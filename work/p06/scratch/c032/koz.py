from math import comb
import sys
def T(n,d):
    s=0
    for j in range(1,n-d+1):
        p=1
        for k in range(j+1,j+d+1): p*=comb(n,k)
        s+=comb(n-1+d,d+j-1)*p
    return s
NVk=lambda n: __import__('math').prod(comb(n,k) for k in range(2,n+1))
for n in [3,4,5]: print(n,[NVk(n)*T(n,d) for d in range(n)])
bad=[]
for n in range(2,int(sys.argv[1])):
    v=[T(n,d) for d in range(n)]
    for d in range(n-1):
        if v[d+1]<v[d]: bad.append((n,d))
    r=min(v[d+1]/v[d] for d in range(n-1))
    if n%20==0 or n<12: print(n,"minratio",r, min(range(n-1),key=lambda d:v[d+1]/v[d]))
print("bad",bad[:20])
