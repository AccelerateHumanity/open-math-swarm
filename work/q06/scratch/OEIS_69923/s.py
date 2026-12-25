import sympy,gmpy2
mn=(10**9,0)
for n in range(1,1501):
    p=sympy.prime(n); b=1<<n
    c=0;x=gmpy2.next_prime(b-1)
    while x<=b+p: c+=1; x=gmpy2.next_prime(x)
    if c==0: print("COUNTEREX",n)
    if n>10 and c<mn[0]: mn=(c,n)
print("min count n>10",mn)
