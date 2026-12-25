import sympy, math
N=20000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for m in range(p,N+1,p): phi[m]-=phi[m]//p
bad=[];minc=None
for k in range(4,N+1):
    if sympy.isprime(k): continue
    S=k*phi[k]//2
    c=0
    # count r coprime with S-r prime
    for r in range(1,k):
        if math.gcd(r,k)==1 and sympy.isprime(S-r):
            c+=1
            if c>=1: break
    if c==0: bad.append(k)
print("bad",bad)
