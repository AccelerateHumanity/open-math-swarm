import sympy
N=200000
from sympy import sieve
lim=2*N*N
# use isprime for products
P=set(sieve.primerange(2,4*N+10))
ip=lambda m: m in P if m<4*N+10 else sympy.isprime(m)
bad={k:[] for k in ['1','2','3a','3b','4','5a','5b']}
M=20000
for n in range(3,M):
  # c1
  if n>5:
    ok=False
    for x in range(1,n//3+1):
      if not ip(2*x-1): continue
      for y in range(x,(n-x)//2+1):
        z=n-x-y
        if ip(2*y-1) and ip(2*z-1) and ip(2*x*y-1) and ip(2*x*z-1) and ip(2*y*z-1): ok=True;break
      if ok:break
    if not ok: bad['1'].append(n)
  def ex(xs,cond):
    for x in xs:
      for y in range(1,n-x):
        z=n-x-y
        if z>0 and cond(x,y,z): return True
    return False
  if n>6 and not ex([3,4,6,10,15],lambda x,y,z: ip(2*y-1) and ip(2*z-1) and ip(2*x*y-1) and ip(2*x*z-1) and ip(2*y*z-1)): bad['2'].append(n)
  if n>6 and not ex([2,3,4],lambda x,y,z: ip(2*x-1) and ip(2*y-1) and ip(2*z-1) and ip(2*x*y*z-1)): bad['3a'].append(n)
  if n>2 and not ex([1,2,3],lambda x,y,z: ip(2*x+1) and ip(2*y+1) and ip(2*z+1) and ip(2*x*y*z+1)): bad['3b'].append(n)
  if n>4 and not ex([3,6],lambda x,y,z: ip(2*y+1) and ip(2*x*y*z-1) and ip(2*x*y*z+1)): bad['4'].append(n)
  if n>5 and not ex([2,6,10],lambda x,y,z: ip(x*y-1) and ip(x*z-1) and ip(y*z-1)): bad['5a'].append(n)
  if n>2 and n!=16 and not ex([1,2,6],lambda x,y,z: ip(x*y+1) and ip(x*z+1) and ip(y*z+1)): bad['5b'].append(n)
print(bad)
