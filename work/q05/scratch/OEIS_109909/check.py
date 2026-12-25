from sympy import isprime
worst=0
for n in range(4,200001):
    for k in range(1,n//2+1):
        if isprime(k*(n-k)-1):
            if k>worst: worst=k; print(n,k,flush=True)
            break
    else:
        print("COUNTEREXAMPLE",n); break
print("done, max minimal k",worst)
