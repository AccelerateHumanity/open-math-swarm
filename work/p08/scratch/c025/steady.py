# v=u^m solves v''+(N-1)/r v'+r^s v^q=0, q=p/m. Emden: y=r^a v, x=log r, a=(s+2)/(q-1),
# y''+d y' - k y + y^q=0, d=N-2-2a, k=a(N-2-a); singular steady state y=k^(1/(q-1)).
# Test: under Joseph-Lundgren d^2>=4(s+2)(N-2-a) the regular solution stays below it.
import random
random.seed(1)
def run(N,s,q):
    a=(s+2)/(q-1); d=N-2-2*a; k=a*(N-2-a); Y=k**(1/(q-1)); al=s+2
    x=-18/al; h=.004
    import math
    v1=1/((s+2)*(N+s))
    r=math.exp(x); y=r**a*(1-v1*r**(s+2)); z=a*y-r**a*v1*(s+2)*r**(s+2)
    f=lambda y,z:(z,-d*z+k*y-max(y,0)**q)
    M=0
    for _ in range(int((25-x)/h)):
        a1=f(y,z);a2=f(y+h/2*a1[0],z+h/2*a1[1]);a3=f(y+h/2*a2[0],z+h/2*a2[1]);a4=f(y+h*a3[0],z+h*a3[1])
        y+=h/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]); z+=h/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1]); M=max(M,y/Y)
    return M,y/Y
c=[0,0]
while min(c)<12:
    N=random.randint(3,14); s=random.uniform(-1.8,-.1); q=1+random.uniform(.1,8)
    a=(s+2)/(q-1)
    if N-2-2*a<=0.3: continue
    J=(N-2-2*a)**2>=4*(s+2)*(N-2-a)
    if c[J]>=12: continue
    c[J]+=1; print("JL" if J else "no",N,round(s,2),round(q,2),"max y/Y, end y/Y =",*("%.6f"%t for t in run(N,s,q)))
