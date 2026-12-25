from math import isqrt
# for prime index p: writes binary file of sorted h = N^2/d - d (d|N^2, d<N): uint64 (h mod 2^64) and float64 (h/scale)
import sys, numpy as np
from sympy import factorint
def seqs(k):
    u,v=1,0
    for _ in range(k): u,v=2*u+3*v,u+2*v
    r,s=1,1
    for _ in range((k-1)//2): r,s=2*r+3*s,r+2*s
    return u//2,r,s
p=int(sys.argv[1])
t,r,s=seqs(p); N=3*t*r*s; assert N*N==3*t*t*(4*t*t-1)
F={3:1}
for x in (t,r,s):
    for q,e in factorint(x).items(): F[q]=F.get(q,0)+e
divs=[1]
for q,e in F.items(): divs=[d*q**i for d in divs for i in range(2*e+1)]
N2=N*N
hs=sorted(N2//d-d for d in divs if d<N)

S=set(hs)
for line in open('/root/lab/tmp/dlt/hits%d.txt'%p):
    j,k=map(int,line.split()); b,c=hs[j],hs[k]; a=c-b
    if a in S and a<=b:
        ds=[(isqrt(h*h+4*N2)-h)//2 for h in (c,b,a)]
        tri=(ds[0],ds[1],ds[2]); print(p,'TRIPLE',tri, 'trivial' if tri==(t,r*r,3*s*s) else 'NEW')
