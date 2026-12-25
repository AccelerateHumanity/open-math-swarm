from sympy import isprime
N=20000
worst=0
for n in range(2,N+1):
    ok=False
    for y in range(1,n):
        x=n-y
        if isprime(x+n*y) and isprime(x*x+n*y*y): ok=True;break
    if not ok: print("FAIL",n)
print("done",N)
