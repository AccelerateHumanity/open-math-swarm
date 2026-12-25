# Numerical checks for G_n (A001333): identity, parity facts, no perfect powers for n <= N.
from sympy import integer_nthroot
N=3000
G=[1,1];F=[0,1]
for n in range(2,N+1):
    G.append(2*G[-1]+G[-2]); F.append(2*F[-1]+F[-2])
for n in range(N+1):
    assert G[n]**2-2*F[n]**2==(-1)**n
    assert G[n]%2==1
    if n%2==0: assert F[n]%2==0
bad=[]
for n in range(N+1):
    g=G[n]
    if g<=1: continue
    for k in range(2,g.bit_length()+1):
        r,ex=integer_nthroot(g,k)
        if ex: bad.append((n,k,r))
print("perfect powers among G_n, 2<=G_n, n<=%d:"%N, bad)
# even-n reduction check: G_n = 4b^2 +- 1
for n in range(2,200,2):
    g=G[n]; b2=F[n]//2
    ok=False
    for s in (1,-1):
        r,ex=integer_nthroot((g-s)//4,2) if (g-s)%4==0 else (0,False)
        ok|=ex
    assert ok,(n)
print("even-n reduction G_n=4b^2+-1 verified for n<200")
