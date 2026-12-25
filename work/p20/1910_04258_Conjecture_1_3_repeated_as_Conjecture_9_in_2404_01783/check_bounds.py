"""Independent numerical check of the proof, in exact/high-precision arithmetic.
(1) brute force A_n^+- from permutations for n <= 7 against the generating function;
(2) signs (-1)^j at the test points t = -exp(-u_j) for 50 <= n <= 90 (polynomial evaluation);
(3) the points u_j are strictly decreasing; (4) the two error bounds of the middle zone."""
from itertools import permutations
from math import comb
from mpmath import mp, mpf, pi, exp, cot, sin, cos, factorial, tan
def coeffs(n,e):
    h=(n+1)//2; v=[k**n+e*k**h for k in range(n+1)]
    return [sum((-1)**i*comb(n+1,i)*v[k-i] for i in range(k+1)) for k in range(n+1)]
for n in range(1,8):
    c={1:[0]*(n+1),-1:[0]*(n+1)}
    for w in permutations(range(n)):
        inv=sum(w[i]>w[j] for i in range(n) for j in range(i+1,n))
        c[(-1)**inv][1+sum(w[i]>w[i+1] for i in range(n-1))]+=2
    assert all(c[e]==coeffs(n,e) for e in (1,-1)),n
print("generating function ok, n<=7")
bad=[]; worst=0; tight=0
for n in range(50,91):
    mp.dps=40+3*n
    h=(n+1)//2
    th=lambda j: j*pi/(n+1) if j<=n//2 else pi/2-pi/(6*(n+1))
    us=[mpf(n)/j if 4*j*j<=n else pi/tan(th(j)) for j in range(1,h+1)]
    if any(us[i]<=us[i+1] for i in range(h-1)): bad.append((n,'order'))
    def ev(c,q):
        s=mpf(0)
        for x in reversed(c): s=s*(-q)+x
        return s
    for j,u in enumerate(us,1):
        q=exp(-u); H={}
        for e in (1,-1):
            H[e]=ev(coeffs(n,e),q)/(1+q)**(n+1)
            if (e==1 or j>=2) and H[e]*(-1)**j<=0: bad.append((n,e,j))
        if 4*j*j>n:
            r=pi/sin(th(j)); s2=sin(th(j))**2
            X=r**(n+1)/factorial(n)*(H[1]+H[-1])/2
            err=abs(X-2*cos((n+1)*th(j)))*s2*(n+1)
            tight=max(tight,err); assert err<=1
            pert=abs(r**(n+1)/factorial(n)*(H[1]-H[-1])/2); worst=max(worst,pert)
print("violations:",bad,"| max error/bound: %.3f | max perturbation %.4f (bound 0.25)"%(tight,worst))
