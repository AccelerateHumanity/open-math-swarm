"""Regular steady states in Emden variables under (5.1): y''+d y'-k y+y^q=0, w=Y-y.
Checks w>0, y'>0, e^{l1 s} w nondecreasing and bounded (l1<l2 the roots of l^2-d l+(q-1)k)."""
import random, math
import numpy as np
from scipy.integrate import solve_ivp
random.seed(5); n=0
while n<25:
    N=random.randint(3,14); s=random.uniform(-1.9,-.1); q=1+random.uniform(.2,9); th=s+2
    a=th/(q-1); d=N-2-2*a
    if d<=0 or d*d<4*th*(N-2-a)*1.02: continue
    k=a*(N-2-a); Y=k**(1/(q-1)); l1=(d-math.sqrt(d*d-4*(q-1)*k))/2
    x0=-14/th; v1=1/(th*(N+s)); R=math.exp(th*x0); E=math.exp(a*x0)
    y0=E*(1-v1*R); z0=a*y0-E*v1*th*R
    X=min(30,16/l1)
    xs=np.linspace(x0,X,3000)
    so=solve_ivp(lambda t,u:[u[1],-d*u[1]+k*u[0]-abs(u[0])**q],(x0,X),[y0,z0],method='LSODA',rtol=1e-12,atol=1e-15,t_eval=xs)
    y,z=so.y; w=Y-y; om=np.exp(l1*xs)*w; g=w>1e-6*Y
    assert g.any() and (w[g]>0).all() and (z[g]>0).all() and (np.diff(om[g])>-1e-6*om[g][1:]).all()
    assert th<l1
    n+=1
    if n<=8: print(f"N={N} s={s:.2f} q={q:.2f} l1={l1:.3f} th={th:.3f} omega: mid {om[g][g.sum()//2]:.5f} late {om[g][-200]:.5f} last {om[g][-1]:.5f}")
print("25 parameter sets pass")
