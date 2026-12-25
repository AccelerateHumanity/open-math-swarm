import numpy as np, sympy as sp
R=np.random.default_rng(1)
def disc(n): return np.sqrt(R.random(n))*np.exp(2j*np.pi*R.random(n))
def cplx(n): return R.normal(size=n)+1j*R.normal(size=n)
m=dict(kernel=-9,torus=-9,poly=-9,sep=-9,pair=-9,matched=-9)
for _ in range(20000):
    n=R.integers(1,8); v=disc(n)*.99; x=cplx(n)
    M=1/(1-np.outer(v,v.conj())); Q=(x@M@x.conj()).real
    m['kernel']=max(m['kernel'],(abs(x.sum())**2-(1-np.prod(abs(v)**2))*Q)/(1+Q))
    a=R.random()*.98; u=np.exp(2j*np.pi*R.random(n)); 
    if _%2: u=np.exp(2j*np.pi*(np.arange(n)+.03*R.normal(size=n))/n)
    m['torus']=max(m['torus'],np.prod(abs(1-a*np.outer(u,u.conj())))/(1-a**n)**n-1)
    u=disc(n) if _%2 else u*(1-.1*R.random(n)); F=abs(1-a*np.outer(u,u.conj())); np.fill_diagonal(F,1)
    m['poly']=max(m['poly'],F.prod()/((1-a**n)/(1-a))**n-1)
    A=1+R.random()*3; p,q=disc(2); m['sep']=max(m['sep'],abs(p-q)**2+(A-1)**2/A-A*abs(1-p*np.conj(q)/A)**2)
    t=R.random()*2/n; z=disc(n) if _%2 else u
    w=z+t*(disc(n) if _%4<2 else z/abs(z))
    P=np.prod(abs(w[:,None]-z[None,:])); m['matched']=max(m['matched'],P/((1+t)**n-1)**n-1)
    X,Y=R.random(2)*3; m['pair']=max(m['pair'],(X*Y+t*t)**2-(X*X+t*t/(1+t))*(Y*Y+t*t*(1+t)))
print("max violation (should be <= ~1e-12):",m)
a,ac,v,vc,w,wc=sp.symbols('a ac v vc w wc') # w=v_j
k=lambda y:1/(1-y*ac)
print(sp.simplify(1/(1-v*wc)-(1-a*ac)*k(v)/(1-a*wc)-(v-a)*k(v)*(wc-ac)/(1-a*wc)/(1-v*wc)), sp.simplify((1-a*ac)*k(v)-ac*(v-a)*k(v)-1))
A,p,q,c=sp.symbols('A p q c') # p=|u|^2,q=|v|^2,c=Re u vbar
print(sp.simplify(A*(1-2*c/A+p*q/A**2)-(p+q-2*c+(A-1)**2/A)-((1-1/A)*(2-p-q)+(1-p)*(1-q)/A)))
X,Y,t=sp.symbols('X Y t')
print(sp.simplify((X**2+t**2/(1+t))*(Y**2+t**2*(1+t))-(X*Y+t**2)**2-t**2*((1+t)*X-Y)**2/(1+t)))
