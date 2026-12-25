"""Checks (a) the signs claimed in the proof at the test points u_j = n/j (j<=J) and
u_k = pi*cot(k*pi/(n+1)) (J<k<=n//2), J = isqrt(n//4), (b) the decreasing order of the points."""
from math import isqrt
from mpmath import mp, mpf, pi, exp, cot
def series(n,h,e,u):
    s=mpf(0);i=1;q=exp(-u);qq=q
    while True:
        c=(mpf(i)**n+e*mpf(i)**h)*qq
        s+= c if i%2==0 else -c
        if i>n/u+5 and abs(c)<mpf(10)**(-mp.dps+5): break
        i+=1; qq*=q
        if i>200000: raise SystemExit("slow")
    return s
bad=[]
for n in list(range(4,131))+[200,301]:
    mp.dps=60+3*n
    h=(n+1)//2; J=isqrt(n//4); M=n//2
    us=[mpf(n)/j if j<=J else pi*cot(j*pi/(n+1)) for j in range(1,M+1)]
    if any(us[i]<=us[i+1] for i in range(M-1)): bad.append((n,'order'))
    # avoid tiny u (slow series): use only u>0.05
    for e in(1,-1):
        for j,u in enumerate(us,1):
            if e==-1 and j==1: continue
            if series(n,h,e,u)*(-1)**j<=0: bad.append((n,e,j))
print("violations:",bad)
