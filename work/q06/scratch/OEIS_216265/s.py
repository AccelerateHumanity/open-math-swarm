import gmpy2,sys
N=int(sys.argv[1]); bad=[]; worst=0
for n in range(1,N+1):
    m=n**3; k=0; found=False
    while k<n:
        if gmpy2.is_prime(m-k): found=True;break
        k+=1
    if not found: bad.append(n)
    else: worst=max(worst,k/ n)
print("fail:",bad[:50], "max gap/n ratio for n>13:",worst)
