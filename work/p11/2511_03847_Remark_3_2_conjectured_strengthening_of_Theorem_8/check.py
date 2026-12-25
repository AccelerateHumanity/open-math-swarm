"""Independent checks of the published proof (integer arithmetic for n<=15; floating point otherwise)."""
import cmath, math
def add(a,b,s=1):
    m=max(len(a),len(b)); a=a+[0]*(m-len(a)); b=b+[0]*(m-len(b)); return [x+s*y for x,y in zip(a,b)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
Q=[[0],[1]]; P=[1]                 # P=(1+2X)^(n+1)
for n in range(14):
    P=mul(P,[1,2])
    Q.append(add(add(add(mul([2,1],Q[n+1]),mul([1,2],Q[n]),-1),P),[1]))
for n in range(1,16):
    q=Q[n]+[0,0,0]; assert q[0]==n*n and min(q[2:])>=0
    if n<=11: assert min(q)>=0
    else:
        k=4*q[2]*(n*n-100)-q[1]**2; assert k>0; print(n,q[1],q[2],k)
    for j in range(1,400):         # Q_n(|z-1|^2)=|G_n(z)|^2 on the circle
        z=2-cmath.exp(1j*math.pi*j/400); u=abs(z-1)**2
        G=abs(sum(z**i for i in range(n)))**2
        assert abs(sum(c*u**i for i,c in enumerate(q))/G-1)<1e-9
assert 256*14/81 > 4*math.pi**2    # transition case constant at n=16
assert 12*math.sqrt(3) > 2*math.pi**2  # small phase constant at n=16
w=9e9
for n in list(range(16,400))+[1000,10**4]:
    for j in range(1,6000):
        t=j*8*math.pi/6000/n
        z=2-cmath.exp(1j*t)
        w=min(w,abs(z**n-1)/abs(z-1)-2*math.pi)
print("min margin over 2pi on sampled points, n>=16:",w)
