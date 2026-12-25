import flint, sys
from math import comb
N=int(sys.argv[1])
bad=[]
for n in range(1,N+1):
    p=flint.fmpz_poly([comb(n,k)**2*comb(n+k,k) for k in range(n+1)])
    c,f=p.factor()
    if len(f)!=1 or f[0][1]!=1: bad.append(n); print("REDUCIBLE",n,f,flush=True)
print("checked up to",N,"bad",bad)
