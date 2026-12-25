"""Independent check of the meaning of the Lean Statement (not rigorous), by power series of log Gamma
via polygamma, not by numerical differentiation; also the remark's value and L_{-3}(2) by its definition."""
from mpmath import mp, mpf, psi, loggamma, log, exp, sqrt, pi, zeta, nstr, binomial
mp.dps = 60
def derivs(k):
    x = mpf(k)
    # log h = 2 logG(3x+1) - x log 729 - 4 logG(x+1) - logG(2x+1)
    l0 = 2*loggamma(3*x+1)-x*log(729)-4*loggamma(x+1)-loggamma(2*x+1)
    l1, l2, l3 = [2*3**(j+1)*psi(j,3*x+1)-4*psi(j,x+1)-2**(j+1)*psi(j,2*x+1) for j in range(3)]
    l1 -= log(729)
    h = exp(l0); h = [h, h*l1, h*(l1**2+l2), h*(l1**3+3*l1*l2+l3)]
    u = 2*x+1
    q = [(27*x*x+18*x+2)/u, mpf(27)/2+1/(2*u**2), -2/u**3, 12/u**4]
    return [q[0]*h[0], q[0]*h[1]+q[1]*h[0], q[0]*h[2]+2*q[1]*h[1]+q[2]*h[0],
            q[0]*h[3]+3*q[1]*h[2]+3*q[2]*h[1]+q[3]*h[0]]
s = [mpf(0)]*4
for k in range(110):
    d = derivs(k)
    r = (27*k*k+18*k+2)*binomial(2*k,k)*binomial(3*k,k)**2/((2*k+1)*mpf(729)**k)
    assert abs(d[0]-r) < mpf(10)**-50
    s = [a+b for a,b in zip(s,d)]
    if k in (0,1,2,3,10): print(k, 'partial sum of third derivatives', nstr(s[3],20))
def kron(n):  # Kronecker symbol (-3/n) = prod over primes: (-3/2) = -1, (-3/3) = 0, (-3/p) by Euler
    v = 1; p = 2
    while n > 1:
        while n % p == 0:
            n //= p
            e = -1 if p == 2 else 0 if p == 3 else pow(-3, (p-1)//2, p)
            v *= -1 if e == p-1 or e == -1 else e
        p += 1
    return v
assert all(kron(n) == [0,1,-1][n%3] for n in range(1,3000))
L = (zeta(2,mpf(1)/3)-zeta(2,mpf(2)/3))/9
print('L', nstr(L,20))
print('errors: remark', nstr(s[0]-9*sqrt(3)/(2*pi),3), 'first', nstr(s[1],3), 'second', nstr(s[2]+12*sqrt(3)*pi,3))
print('third', nstr(s[3],25), '1456L', nstr(1456*L,25), 'third/L', nstr(s[3]/L,30))
