from sympy import totient, isprime, primerange
N=3000
phi=[0]+[int(totient(i)) for i in range(1,N+1)]
P=list(primerange(2,N))
bad=[[],[],[]]
for n in range(3,N+1):
  ps=[p for p in P if p<n]
  if not any(isprime((phi[p]*phi[n-p])**4+1) for p in ps): bad[0].append(n)
  if not any(isprime((phi[p]*phi[n-p])**2+1) for p in ps): bad[1].append(n)
  if n>3 and not any(isprime(((p+1)*phi[n-p])**2+1) for p in ps): bad[2].append(n)
print(bad)
