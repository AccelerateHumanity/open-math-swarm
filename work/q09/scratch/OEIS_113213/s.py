import sys
try:
    from gmpy2 import is_prime
except ImportError:
    from sympy import isprime as is_prime
P=[p for p in range(3,2000) if all(p%q for q in range(2,int(p**.5)+1))]
best=[];mx=0;done=0
for n in range(1,601):
    N=1<<n; m=0 if n==1 else 1; found=False
    r=[(p,N%p) for p in P]
    while m<N:
        if n<14 or all((x-m)%p and (x+m)%p for p,x in r):
            if is_prime(N-m) and is_prime(N+m): found=True;break
        m+=1 if n<3 else 2
    if not found: print("none",n); continue
    done=n; best.append((m/n**3,n,m)); 
    if n<=12: print(n,m)
best.sort(reverse=True); print("done to",done,best[:8]); print("max for n>=100",max(b for b in best if b[1]>=100))
