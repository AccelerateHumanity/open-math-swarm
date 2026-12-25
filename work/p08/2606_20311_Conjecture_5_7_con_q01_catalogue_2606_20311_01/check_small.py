def primes(n): return [p for p in range(2,n) if all(p%d for d in range(2,int(p**.5)+1))]
def coef(p,q):
    N=2*(q-1)+p*(p-1)*(q-1)+1
    a=[0]*N;a[0]=1
    def mul(d):
        for i in range(N-1,d-1,-1):a[i]-=a[i-d]
    def div(d):
        for i in range(d,N):a[i]+=a[i-d]
    mul(q);mul(q);mul(p);mul(p*p*q);div(1);div(1);div(p*p);div(p*q)
    return a
for p in primes(48):
  for q in primes(80):
    if p==q: continue
    a=coef(p,q); neg=[(i,c) for i,c in enumerate(a) if c<0]
    exp=not(p==2 and q%4==1)
    assert bool(neg)==exp,(p,q)
    if p>2 and (p in(3,5) or q==p+2 or p in (11,13)) and q<45: print(p,q,neg[:4])
