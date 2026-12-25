from gmpy2 import is_prime, mpz
import sys
mn=10**9;arg=None
for n in range(1,301):
    b=mpz(n)**n
    c=sum(1 for p in range(0,n*n+1) if is_prime(b+p))
    if c<= (2 if n>10 else 5): print(n,c,flush=True)
    r=c/(n/ (n*__import__('math').log(n)) * n) if n>1 else 0
print("done")
