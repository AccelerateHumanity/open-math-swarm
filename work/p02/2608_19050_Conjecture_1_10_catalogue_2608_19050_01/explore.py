from rot import *
from mpmath import sinh,cosh
import math
N=130
b=[mpf(0),mpf(1)]
for k in range(2,N): b.append(G(mpf(1),b[k-2]))
S=[sqrt(x) for x in b]
def d(s):
    if s==0: return 1/sqrt(mpf(2))
    lo,hi=mpf(0),mpf(5)
    for _ in range(90):
        u=(lo+hi)/2
        if s*s*(sinh(2*u)-2*u)<1: lo=u
        else: hi=u
    return s*cosh(lo)
print("S",[round(float(x),4) for x in S[:12]])
print("e",[round(float(S[i+1]-S[i]),4) for i in range(12)],[round(float(S[i+1]-S[i]),5) for i in (40,41,100,101)], 'gamma',float(d(mpf(1))/2))
for j in list(range(0,45)):
    if j==1: continue
    dj=d(S[j]); 
    # first n0>=j such that S[n+j+1]-S[n]<=d for n=n0,n0+1
    n0=next((n for n in range(j,N-j-3) if S[n+j+1]-S[n]<=dj and S[n+j+2]-S[n+1]<=dj),None)
    n1=next((n for n in range(j,N-j-3) if S[n+j+1]-S[n]<=S[j] and S[n+j+2]-S[n+1]<=S[j]),None)
    mg=min([(float(G(b[j],b[n])-b[j+n+1]),n) for n in range(max(j,0),(n0 or 60))]+[(9,-1)])
    print(j,'d-lim',round(float(dj-(j+1)*d(mpf(1))/2),4),'n0',n0,'slack',n0 and round(float(dj-max(S[n0+j+1]-S[n0],S[n0+j+2]-S[n0+1])),5),'n0 simple',n1,'min direct gap',mg)
