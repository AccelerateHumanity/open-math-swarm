import sympy, signal, sys
def step(n):
    p=max(sympy.factorint(n, limit=None))
    return int(str(n//p)+str(p))
hard=[];maxk=0
for n in range(2,3001):
    m=n;k=0
    while not sympy.isprime(m):
        if m>10**45: hard.append((n,k,m)); break
        m=step(m);k+=1
    else:
        if k>maxk: maxk=k; print("new max steps",n,k,m,flush=True)
print("unresolved under 1e45:",len(hard),hard[:20])
