from sympy import primerange, legendre_symbol
mn=10**9
for n in range(1,20001):
    c=sum(1 for p in primerange(n*n+1,(n+1)**2) if p>2 and legendre_symbol(n%p,p)==1)
    if c==0: print("FAIL",n)
    mn=min(mn,c) if n>10 else mn
print("checked to 20000; min count for n>10:",mn)
