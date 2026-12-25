import gmpy2
mx=0
for n in range(1,401):
    if n==4: continue
    k=1
    while True:
        p=gmpy2.mpz(1)
        for i in range(1,n+1): p*=k+i
        if gmpy2.is_prime(p+1,25): break
        k+=1
    if k>mx: mx=k; print(n,k,flush=True)
print("done all n<=400, max",mx)
