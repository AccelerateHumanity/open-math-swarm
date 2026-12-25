"""Checks for writeup.md: exact identities (sympy) and a random numerical test of the chain K<=B<=L<=2T<=2K."""
import sympy as sp, random, math
e=sp.symbols('e'); y=sp.Matrix(sp.symbols('y1:4')); one=sp.ones(1,3)
N=sp.Matrix([[-7,-1,-1],[-1,8,-1],[-9,6,-1]])
F=lambda b: sp.expand((one*b)[0]**2/2-sum(t*t for t in b))
x=y+e*N*y
assert sp.expand(F(x)-(F(y)-e*(3*y[0]**2+3*y[1]**2+y[2]**2)+e**2*F(N*y)))==0
m=[-3,-3,9]
S=(one*x)[0]/2
w=[sp.expand(x[i]-e*m[i]*S) for i in range(3)]
for i in range(3): print('w%d ='%(i+1), sp.collect(w[i],list(y)))
# in b-coordinates a_i=b_i-sigma/6: F = 2(a1a2+a2a3+a3a1)
a=[y[i]-(one*y)[0]/6 for i in range(3)]
assert sp.expand(F(y)-2*(a[0]*a[1]+a[1]*a[2]+a[2]*a[0]))==0
# harmonic points
t,u=sp.symbols('t u'); L=lambda t: sp.Matrix([t*t-t,1-t,t]); P=sp.Matrix([1,0,0])
q2=lambda a,b: sum(a[i]*b[j] for i in range(3) for j in range(3) if i!=j)
assert sp.expand(q2(L(t),L(u))-(t-u)**2)==0 and sp.expand(q2(L(t),P))==1
assert sp.simplify(-(t-u)**2*P+2*L(t)+2*L(u)-4*L((t+u)/2))==sp.zeros(3,1)
assert sp.simplify(-L(t)+2*L(u)+2*(t-u)**2*P-L(2*u-t))==sp.zeros(3,1)
print('identities ok')
# the descent step, random exact-free test
rnd=random.Random(1); bad=0
for _ in range(20000):
    z1=math.exp(rnd.uniform(0,3)); z2=z1/(z1-1)*math.exp(rnd.uniform(0,2)) if z1>1 else 5
    d=rnd.uniform(.01,1)
    ep=min(1/300, d/(30+27*z2), 1/(6+13.5*z1))
    Y=[rnd.random()**4 for _ in range(3)]
    if Y[1]+Y[2]<d*Y[0]: continue
    W=[float(v.subs(dict(zip(y,Y))).subs(e,ep)) for v in []] or None
    X=[Y[i]+ep*sum(int(N[i,j])*Y[j] for j in range(3)) for i in range(3)]; s=sum(X)/2
    W=[X[i]-ep*m[i]*s for i in range(3)]
    if W[2]<0: W=[W[0]+W[2]*z1,W[1]+W[2]*z2,0]
    bad+= min(W)<-1e-12
print('violations of the descent step:',bad)
