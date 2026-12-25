def isprime(x):
    return x>1 and all(x%d for d in range(2,int(x**.5)+1))
ps0=[x for x in range(2,100000) if isprime(x)]
def prime(k): return ps0[k-1]
N=400
ps=[prime(k) for k in range(1,N+1)]
def ok(m,n):
    seen=set()
    P=1
    for k in range(n):
        P=P*ps[k]%m
        if (-P)%m in seen: return False
        seen.add(P)
    return True
m=2
for n in range(1,N+1):
    # a(n) nondecreasing since condition monotone in n
    while not ok(m,n): m+=1
    flag = "" if isprime(m) else " COMPOSITE"
    flag2 = "" if (n<2 or m<n*n) else " >=n^2"
    if flag or flag2 or n<=30 or n%50==0: print(n,m,flag,flag2,flush=True)
