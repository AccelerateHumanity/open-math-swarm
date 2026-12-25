import cypari2; pari=cypari2.Pari()
from analyze import fieldclasses
x=pari('x'); y=x+1
for k in range(1,16):
  for m in range(0,16):
    D=x*y**m*(y**(k+1)-1)+x**(m+1)*y**k+x**(m+k)
    c=[int(pari.polcoef(D,i)) for i in range(int(pari.poldegree(D))+1)]
    ok,cl=fieldclasses(c)
    if ok: print(k,m,sorted(cl), pari.factor(D)[0])
