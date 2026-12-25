from math import isqrt
from collections import defaultdict
R=defaultdict(list)
for l in range(0,41):
    a=l-1
    for t in range(max(2,l+2),40000//(l+1)):   # k=(l+1)t, k>=(l+1)(l+2) for l>0
        k=(l+1)*t
        D=a*a+4*(k-1); d=isqrt(D)
        if d*d!=D: continue
        v=1+k*(k-l)
        N=2*k+(v-1)*a
        if N%d: continue
        q=N//d
        if (v-1-q)%2 or abs(q)>v-1: continue
        if v*k%((l+1)*(l+2)): continue
        R[l].append((v,k,l,1))
# check polynomial remainder identity: d | 2k+(v-1)a  => d | (a+2)^2 (a-2)(a^2+2a-4)
for l in R:
    a=l-1
    for v,k,_,_ in R[l]:
        d=isqrt(a*a+4*(k-1)); assert ((a+2)**2*(a-2)*(a*a+2*a-4))%d==0
for l in sorted(R): print(l,len(R[l]),R[l][:6])
