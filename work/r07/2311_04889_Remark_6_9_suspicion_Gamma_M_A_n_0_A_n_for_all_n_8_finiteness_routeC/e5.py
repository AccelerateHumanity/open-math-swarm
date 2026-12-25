import numpy as np
from itertools import permutations, combinations
from e4p import pres
from tc import enum
E,s,rel=pres(5)
T=[np.array(x) for x in enum(10,rel,[[s(0,1)]],3000000,True)]
np.save('k5.npy',np.array(T))
N=len(T[0]); one=np.arange(N)
def w(*l):
    r=one
    for x in l: r=T[x][r]   # right action: apply letters left to right
    return r
S=lambda a,b:s(a,b)-1
def z(a,b,c): return w(*([S(a,b),S(b,c)]*3))
eq=lambda x,y:bool((x==y).all())
mul=lambda x,y:y[x]
z0=z(0,1,2)
print("z order2",eq(mul(z0,z0),one), "z=1",eq(z0,one))
for t in permutations(range(5),3): print(t,"same as z123",eq(z(*t),z0), "commutes",eq(mul(z(*t),z0),mul(z0,z(*t))))
for i,e in enumerate(E):
    g=T[i]; c=mul(mul(g,z0),g)
    print(e,"conj z123:", [t for t in permutations(range(5),3) if eq(z(*t),c)])
