# (1) formalised example: maximal radii of f and of -f computed separately, numerically.
# (2) the example f_* of arXiv:2610.24953 Section 6: is R(-f_*) also finite? (R(f_*)={0,q})
import numpy as np
def radii(f,G,P,n=241,N=200000,tol=1e-9):
    r=np.arange(1,N+1)*(P/N); out=[]
    for x in np.linspace(0,P,n,endpoint=False)+0.00123:
        A=(G(x+r)-G(x-r))/(2*r); k=A.argmax()
        out.append(0. if A[k]<=f(x)+tol else r[k])
    return np.array(out)
def show(name,v): 
    u=np.unique(np.round(v,3)); print(name,'distinct (3 digits):',len(u),u[:12],'...' if len(u)>12 else '')
phi,eps=.1,.01; P=2*np.pi+2*phi; s=np.sin(phi-eps)/eps
g0=-np.cos(eps-phi)+s*eps**2/2
def red(x): return (x+P/2)%P-P/2
G=lambda x: np.where(abs(red(x))<=eps,g0-s*red(x)**2/2,-np.cos(abs(red(x))-phi))
f=lambda x: float(np.sign(red(x))*np.where(abs(red(x))<=eps,-s*abs(red(x)),np.sin(abs(red(x))-phi)))
show('example  f',radii(f,G,P)); show('example -f',radii(lambda x:-f(x),lambda x:-G(x),P))
lo,hi=.01,np.pi/4
for _ in range(100):
    m=(lo+hi)/2
    if m+1/np.tan(m)>np.pi: lo=m
    else: hi=m
for d in (.002,.01):
    th=lo-d; q=1/np.tan(th); l=th+q-np.pi; Q=np.pi+2*l
    ok=0<l<th and np.sin(th-l)>np.sin(th)*np.cos(th) and np.cos(l)>2/np.pi
    def F(x):
        x=x%Q; return float(np.where(x<=2*l,-np.pi/(2*l)*np.sin(np.pi*x/(2*l)),np.sin(x-2*l)))
    def H(x): # periodic primitive (mean zero)
        x=x%Q; return np.where(x<=2*l,np.cos(np.pi*x/(2*l))-1,-1-np.cos(x-2*l))
    print('f_*: theta',th,'l',l,'q',q,'parameter conditions',ok)
    show('  f_*',radii(F,H,Q)); show(' -f_*',radii(lambda x:-F(x),lambda x:-H(x),Q))
