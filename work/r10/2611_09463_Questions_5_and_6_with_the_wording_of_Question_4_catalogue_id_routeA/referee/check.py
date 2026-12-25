# Referee's own test (exact rationals). Points of X_theta: Tf finitely supported on a finite tree.
# Outside the support subtree values decay by theta, so sup norm of differences is attained on the finite tree.
from fractions import Fraction as Q
import random, itertools, math
random.seed(5)
nodes=[()]+[s for k in(1,2,3) for s in itertools.product(range(3),repeat=k)]
def s(t):
    t=t-math.floor(t); return min(t,Q(1,2)-t)/4 if t<Q(1,2) else Q(0)
# Section 2 construction with Z = {+-n0 * q^i * e_s}, beta(zeta)=1 on Z.
def h(q,n0,k,t):            # phi=q^-k e_s ; n*phi in Z iff n = n0*q^(i+k)
    f=lambda u: max(s(n0*q**(i+k)*u)/(n0*q**(i+k)) for i in range(-k,5) if i+k>=0)
    return f(t)-f(-t)
def g_exact(k,q,t):         # section 5(a) map
    u=t*q**k; fl=math.floor(u); r=u-fl; return (fl+(r+r*r)/2)/Q(q)**k
def pt(th):
    f={}
    for v in nodes:
        a=Q(random.randint(-40,40),random.choice([7,16,20])) if random.random()<.6 else Q(0)
        f[v]=a+(th*f[v[:-1]] if v else 0)
    return f
bad=0; tests=0
for q in(2,3,5):
    th=Q(1,q)
    for _ in range(4000):
        x=pt(th)
        if random.random()<.8:   # differences near integers
            y=dict(x); d=pt(th); m=max(map(abs,d.values())) or Q(1)
            r=random.randint(1,4)+random.choice([Q(0),Q(1,1000),Q(-1,1000)])
            y={v:x[v]+d[v]*r/m for v in nodes}
        else: y=pt(th)
        N=max(abs(x[v]-y[v]) for v in nodes)
        M=max(abs(g_exact(len(v),q,x[v])-g_exact(len(v),q,y[v])) for v in nodes)
        tests+=1; bad+= math.floor(N)!=math.floor(M)
print("5(a) map: tests",tests,"step violations",bad)
# h: periodicity, homogeneity along E: h_{phi/q}(t/q)=h_phi(t)/q, slope <=1/2, positivity
b=0
for q in(2,3,5):
  for n0 in(1,2,3):
    for _ in range(400):
        t=Q(random.randint(-999,999),random.randint(1,200)); u=t+Q(1,random.randint(50,5000))
        b+= h(q,n0,0,t+1)!=h(q,n0,0,t)
        b+= abs(h(q,n0,0,t)-h(q,n0,0,u))>(u-t)/2
    b+= h(q,n0,0,Q(1,8*n0))<Q(1,64*n0)
print("h checks bad:",b)
# hard-direction sanity: theta=2/3: g_k(t)=theta^k g(t/theta^k) with g 1-periodic part cannot be 1-periodic at level 1
g=lambda t:g_exact(0,2,t)
bad=sum((Q(2,3)*g(Q(3,2)*(t+1))-Q(2,3)*g(Q(3,2)*t))!=1 for t in[Q(i,17) for i in range(17)])
print("theta=2/3 forced level-1 map violates g(t+1)=g(t)+1 at",bad,"of 17 points")
