# Direct test in ORIGINAL variables: i v_t + v_xx + (1+t)^{-a(p-1)}|v|^{p-1}v=0, N=1, data built from A(s0) by formula (7.4);
# reports ||v-e^{ig}v_app|| (inf over g) and the raw phase-aligned drift.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ref import *
p,beta=3,.2; al=beta*(2-(p-1)/2); M=build(p,beta,6); kap=1-2*beta   # beta=a(p-1)/(2-sigma), sigma=(p-1)/2
t0=60.; T=1500.; L=600.;n=2**13
X=(np.arange(n)-n//2)*(2*L/n); hx=2*L/n; K=np.fft.fftfreq(n,hx)*2*np.pi
def lift(prof,t):
    y=(1+t)**-beta*X; pr=np.interp(y,M['x'],prof.real,0,0)+1j*np.interp(y,M['x'],prof.imag,0,0)
    # spectral interpolation instead of linear
    c=np.fft.fft(prof)/len(prof); ok=np.abs(y)<39; pr=np.zeros(n,complex); pr[ok]=np.exp(1j*np.outer(y[ok]-M['x'][0],M['k']))@c
    return (1+t)**(-beta/2)*np.exp(1j*beta*X**2/(4*(1+t)))*pr
s=lambda t:(1+t)**kap/kap
v=lift(A(M,s(t0)),t0); t=t0; dt=.01; out=[60,120,250,500,1000,1500]
half=np.exp(-1j*K**2*dt/2)
while t<T+dt/2:
    if out and t>=out[0]-dt/2:
        va=lift(M['R']+0j,t); vA=lift(A(M,s(t)),t); D=lambda u:np.sqrt(max(0,(np.sum(abs(v)**2)+np.sum(abs(u)**2)-2*abs(np.sum(v*np.conj(u))))*hx))
        print("t=%6.0f s=%6.2f dist(v_app)=%.3e  dist*s^2=%.3f  dist(A)=%.2e"%(t,s(t),D(va),D(va)*s(t)**2,D(vA)),flush=True); out.pop(0)
    v=np.fft.ifft(half*np.fft.fft(v)); tm=t+dt/2; v=v*np.exp(1j*dt*(1+tm)**-al*abs(v)**(p-1)); v=np.fft.ifft(half*np.fft.fft(v)); t+=dt
