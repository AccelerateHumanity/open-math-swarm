from sympy import isprime
N=3000
for n in range(1,N):
    a=sum(1 for x in range(1,n) if isprime(n*x+n-x) and isprime(n*(n-x)-x))
    if (a==0 and n>2) or (a==1)!= (n in (3,4,6,20,24)): print("c12",n,a)
    if n>1 and not any(isprime(n*x+n-x) and isprime(n*(n-x)+x) for x in range(1,n)) : print("c3",n)
    if n>1 and not any(isprime(n*x*x+n-x) for x in range(1,n)): print("c4",n)
    if n>1 and not any(isprime(x**4+n*(n-x)) for x in range(1,n)): print("c5",n)
    if n>5 and not any(isprime(n-q) and isprime(n*q*q+1) for q in range(1,n)): print("c6",n)
