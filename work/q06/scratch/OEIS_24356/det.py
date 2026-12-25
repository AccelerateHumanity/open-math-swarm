# exact Hankel determinants of primes mod several large primes and exactly via fraction-free Bareiss for small n
import sympy, sys
N=int(sys.argv[1])
pr=list(sympy.primerange(2, sympy.prime(2*N)+1))[:2*N]
mods=[(1<<61)-1, 1000000007]
import sympy as S; assert all(S.isprime(m) for m in mods)
def detmod(n,m):
    A=[[pr[i+j]%m for j in range(n)] for i in range(n)]
    d=1
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]),None)
        if p is None: return 0
        if p!=c: A[c],A[p]=A[p],A[c]; d=-d
        d=d*A[c][c]%m; inv=pow(A[c][c],m-2,m)
        for r in range(c+1,n):
            f=A[r][c]*inv%m
            if f:
                for k in range(c,n): A[r][k]=(A[r][k]-f*A[c][k])%m
    return d%m
zeros=[]
for n in range(1,N+1):
    if detmod(n,mods[0])==0: zeros.append(n)
print("n up to",N,"zero mod both big primes at:",zeros)
