import gmpy2
surv=[]
for n in range(2,3000):
    ok=False
    for k in range(1,300):
        if gmpy2.is_prime(2*gmpy2.mpz(n)**k-1):
            ok=True;break
    if not ok: surv.append(n)
print(surv)
