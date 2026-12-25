import sys
from sympy import factorint
def seqs(k):
    u,v=1,0
    for _ in range(k): u,v=2*u+3*v,u+2*v
    r,s=1,1
    for _ in range((k-1)//2): r,s=2*r+3*s,r+2*s
    return u//2,r,s
for p in map(int,sys.argv[1:]):
    t,r,s=seqs(p)
    fs=[factorint(x) for x in (t,r,s)]
    nd=1
    for f in fs:
        for e in f.values(): nd*=2*e+1
    print(p, fs, 'd(N^2)/3=',nd, flush=True)
