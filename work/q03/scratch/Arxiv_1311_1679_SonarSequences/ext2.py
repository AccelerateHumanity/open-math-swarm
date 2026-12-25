import sys
from sympy import isprime
def lift3(p):
    f=[((i-1)**2+1)%p for i in range(p+3)]; f[1]=p+1; f[p+2]=p+2; return f
def can_append(f,m):
    n=len(f)
    D=[set() for _ in range(n+1)]
    for h in range(1,n):
        for i in range(n-h): D[h].add(f[i+h]-f[i])
    lo,hi=min(f),max(f)
    res=[]
    for v in range(hi-m+1,lo+m):
        if all(v-f[n-h] not in D[h] for h in range(1,n+1)): res.append(v)
    return res
for p in [int(a) for a in sys.argv[1:]]:
    f=lift3(p); m=p+4
    for name,g in [("f",f),("rev",f[::-1])]:
        print(p,name,"append opts:",can_append(g,m))
