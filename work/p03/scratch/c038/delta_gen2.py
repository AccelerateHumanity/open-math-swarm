# for prime index p: writes binary file of sorted h = N^2/d - d (d|N^2, d<N): uint64 (h mod 2^64) and float64 log2(h)
import sys, numpy as np
from sympy import factorint
def seqs(k):
    u,v=1,0
    for _ in range(k): u,v=2*u+3*v,u+2*v
    r,s=1,1
    for _ in range((k-1)//2): r,s=2*r+3*s,r+2*s
    return u//2,r,s
p=int(sys.argv[1]); out=sys.argv[2]
t,r,s=seqs(p); N=3*t*r*s; assert N*N==3*t*t*(4*t*t-1)
F={3:1}
for x in (t,r,s):
    for q,e in factorint(x).items(): F[q]=F.get(q,0)+e
divs=[1]
for q,e in F.items(): divs=[d*q**i for d in divs for i in range(2*e+1)]
N2=N*N
hs=sorted(N2//d-d for d in divs if d<N)
M=(1<<64)-1
lo=np.array([h&M for h in hs],dtype=np.uint64)
import math
def lg(h):
    b=h.bit_length(); sh=max(0,b-60)
    return math.log2(h>>sh)+sh
fl=np.array([lg(h) for h in hs])
with open(out,'wb') as f:
    np.array([len(hs)],dtype=np.uint64).tofile(f); lo.tofile(f); fl.tofile(f)
with open(out+'.N','w') as f: f.write(str(N))
print(p,len(hs),file=sys.stderr)
