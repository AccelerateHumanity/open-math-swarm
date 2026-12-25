"""Exact-rational evaluation of the bounds of Theorem E (see writeup).
rho(s,n)=1/(3-2(n/(n-s))^s); theta(s,n): upper bounds for Theta_1..Theta_s by iterating the monotone recursion from 1."""
from fractions import Fraction as Q
def up(x): return Q(int(x*10**14)+1,10**14)      # round up
def rho(s,n):
    d=3-2*Q(n,n-s)**s
    return up(1/d) if d>0 else None
def theta(s,n):
    a=rho(s,n)/(n-s); T=[Q(1)]*(s+1)
    for _ in range(200):
        N=[Q(1)]
        for k in range(1,s+1):
            N.append(min(T[k],up((s-k+1)*a*(k*sum(T[k-1:])+Q(k*(k-1),2)*T[k-1]))))
        T=N
    return T
def E1(s,n): return sum(theta(s,n)[1:])
def step_ok(t,t2,n):
    if n<=t2 or rho(t,n) is None or rho(t2,n) is None: return False
    return t2*(1-theta(t2,n)[1])>=n*rho(t2,n)*E1(t,n)
def block_ok(t,k,n):        # needs k<=t2+1
    if n<=t or rho(t,n) is None: return False
    e=E1(t,n); N=n+1; d=(1+e)/N
    return d*(k-2)<3 and N*e<=Q(k-1,2)*(1-d*(k-2)/3)
def first(f):
    n=3
    while not f(n): n+=1
    return n
if __name__=="__main__":
    for t,t2 in [(1,2),(2,3),(2,4),(3,4),(3,5),(3,6)]: print("step",t,t2,"n0 =",first(lambda n:step_ok(t,t2,n)))
    for t,k in [(1,4),(2,6),(3,7),(3,8)]: print("block t=%d vs t2>=%d: n0 ="%(t,k-1),first(lambda n:block_ok(t,k,n)))
    for t in range(1,13): print("11(t+1)^3 check",t,step_ok(t,t+1,11*(t+1)**3),"11(2t+1)^3 block",block_ok(t,2*t+2,11*(2*t+1)**3))
