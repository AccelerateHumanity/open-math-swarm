# Conjecture 7.1 of arXiv 2611.14403, N=1: solve iZ_t+Z_yy+|Z|^{p-1}Z+q(t)y^2Z=0 BACKWARD from Z(T)=R,
# q=b(1-b)/(4(1+(1-2b)t)^2); print t^2 * dist(Z(t), {e^{ig}R}) in L2: should stay bounded uniformly in T.
import numpy as np
L=60.;n=1024;y=(np.arange(n)-n/2)*(2*L/n);k=np.fft.fftfreq(n,2*L/n)*2*np.pi;dx=2*L/n
def run(p,b,T,dt=0.005):
    R=((p+1)/2/np.cosh((p-1)/2*y)**2)**(1/(p-1)); Z=R.astype(complex); t=T; out={}
    W=np.where(abs(y)>45,(abs(y)-45)/15,0)**2   # absorber, only far away
    lin=np.exp(1j*k*k*dt); cks=[2,4,8,16,32,64]
    def h(Z,q): return Z*np.exp(-0.5j*dt*(abs(Z)**(p-1)+q*np.minimum(abs(y),45)**2)-W*dt)
    while t>2-1e-9:
        for c in cks:
            if abs(t-c)<dt/2 and c not in out:
                ip=abs((Z*R).sum()*dx); out[c]=np.sqrt(max(0,(abs(Z)**2).sum()*dx+(R*R).sum()*dx-2*ip))
        q=b*(1-b)/(4*(1+(1-2*b)*(t-dt/2))**2)
        Z=h(np.fft.ifft(lin*np.fft.fft(h(Z,q))),q); t-=dt
    return out
for p,b in((2.,.2),(3.,.2),(3.,.35)):
    for T in(16,32,64): print(p,b,T,{c:round(v*c*c,4) for c,v in run(p,b,T).items()},flush=True)
