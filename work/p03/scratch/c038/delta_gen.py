# writes sorted list of h = N^2/d - d for d | N^2, d < N (as decimal strings) for given p
import sys
from sympy import factorint
from itertools import product
def seqs(k):
    u,v=1,0
    for _ in range(k): u,v=2*u+3*v,u+2*v
    r,s=1,1
    for _ in range((k-1)//2): r,s=2*r+3*s,r+2*s
    return u//2,r,s
p=int(sys.argv[1]); t,r,s=seqs(p); N=3*t*r*s; assert N*N==3*t*t*(4*t*t-1)
F={3:1}
for x in (t,r,s):
    for q,e in factorint(x).items(): F[q]=F.get(q,0)+e
divs=[1]
for q,e in F.items():
    divs=[d*q**i for d in divs for i in range(2*e+1)]
N2=N*N
hs=sorted(N2//d-d for d in divs if d<N)
print(len(hs), file=sys.stderr)
print(N)
for h in hs: print(h)
