from fractions import Fraction as F
import sys
N=int(sys.argv[1]); J=4
h=[F(0)]*(J+1)
for k in range(1,N+1):
    D=F(k)
    for j in range(1,J+1):
        h[j]+=1/D; D=D*h[j]
    if k in (11,12,100,N): print(k,[float(x) for x in h[1:]], [x.denominator==1 for x in h[2:]])
