# Sanity checks for the lemmas in writeup.md (not part of the proof).
import math, random
random.seed(1)
tau=lambda s: s+math.sin(2*math.pi*s)/(4*math.pi)
# 1. scaled maps (1/d) tau(d t) in a sup of coordinates preserve floors of distances
bad=0
for _ in range(200000):
    n=random.randint(1,4); ds=[random.choice([1,2,3,4,8]) for _ in range(n)]
    x=[random.uniform(-3,3) for _ in ds]; y=[random.uniform(-3,3) for _ in ds]
    f=lambda v:[tau(d*t)/d for d,t in zip(ds,v)]
    N=lambda a,b:max(abs(s-t) for s,t in zip(a,b))
    a,b=N(x,y),N(f(x),f(y))
    if min(abs(a-round(a)),abs(b-round(b)))>1e-9 and math.floor(a)!=math.floor(b): bad+=1
print("floor violations",bad)
# 2. bound sup_a sum_w (1/w)(exp(-a w^2)-exp(-2 a w^2)), 0<a<=2 pi^2
m=0
for k in range(0,60):
    a=2*math.pi**2*0.8**k
    W=int(8/math.sqrt(a))+3
    m=max(m,sum((math.exp(-a*w*w)-math.exp(-2*a*w*w))/w for w in range(1,W)))
print("sup of Theta sum",m, "limit log(2)/2 =",math.log(2)/2)
# 3. homogeneity: Fourier coefficients c_{rp}(w)=r c_p(r w); sigma_p of period 1/m, r=m/l
def coef(s,w,n=20000):
    z=0
    for i in range(n):
        t=(i+.5)/n; z+=s(t)*complex(math.cos(2*math.pi*w*t),-math.sin(2*math.pi*w*t))
    return z/n
m_,l=2,3; r=m_/l
def sp(t):  # 1/2-periodic, nontrivial, sp(t)+t increasing
    u=(m_*t)%1.0; return (u*u-u)/m_
srp=lambda t:r*sp(t/r)
for w in range(1,8):
    a=r*w; rhs=r*coef(sp,round(a)) if abs(a-round(a))<1e-9 else 0
    assert abs(coef(srp,w)-rhs)<1e-3,(w,coef(srp,w),rhs)
print("homogeneity ok")
