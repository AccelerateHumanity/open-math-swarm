from math import factorial
from fractions import Fraction
import mpmath
N=400
f=[factorial(i) for i in range(N+2)]
S=[]
for n in range(N+1):
    t=0
    for a in range(n+1):
        for b in range(n-a+1):
            t+=(f[n]//(f[a]*f[b]*f[n-a-b]))**3
    S.append(t)
print(S[:8])
ok=all(S[n+2]*S[n]>S[n+1]**2 for n in range(N-1)); print("logconvex",ok)
mpmath.mp.dps=60
r=[mpmath.root(S[n],n) for n in range(1,N+1)]
q=[r[i+1]/r[i] for i in range(len(r)-1)]
print("dec",all(q[i+1]<q[i] for i in range(len(q)-1)))
print([float(S[n+1]/mpmath.mpf(S[n])) for n in (10,100,399)])
