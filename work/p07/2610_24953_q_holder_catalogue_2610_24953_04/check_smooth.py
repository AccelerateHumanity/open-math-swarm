# Smooth variant f_eta (regularised maximum at the corner z=eps); grid quadrature. phi=1/10, eps=1/100.
import numpy as np
phi,eps,eta=.1,.01,.004; P=2*np.pi+2*phi; s=np.sin(phi-eps)/eps
u=np.linspace(-1,1,20001); b=np.zeros_like(u); b[1:-1]=np.exp(-1/(1-u[1:-1]**2)); b/=b.sum()
I1=np.cumsum(b); th1=2*I1-1; c=np.cumsum(th1)*(u[1]-u[0]); c+=1-c[-1]      # theta''=2b, theta(+-1)=1
def theta(t):   # smooth, even, convex, =|t| for |t|>=eta
    return np.where(np.abs(t)>=eta,np.abs(t),eta*np.interp(t/eta,u,c))
def f(x):
    z=(x+P/2)%P-P/2; a=np.abs(z); A=-s*a; B=np.sin(a-phi)
    v=np.where(a<.05,(A+B+theta(A-B))/2,B)
    return np.sign(z)*v
N=4000000; d=P/N; g=np.arange(N+1)*d
F=np.concatenate([[0],np.cumsum(f(g[:-1]+d/2))*d]); print('mean',F[-1])
G=lambda x:np.interp(x%P,g,F)
r=np.arange(1,200001)*(P/200000); out={}
xs=np.concatenate([np.linspace(-P/2,P/2,1203)[1:-1],np.linspace(-.03,.03,401)+1e-6])
for x in xs:
    A=(G(x+r)-G(x-r))/(2*r); k=A.argmax()
    v=0. if A[k]<=f(np.array(x))+1e-7 else round(float(r[k]),2)
    out[v]=out.get(v,0)+1
print(sorted(out.items()))
