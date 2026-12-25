"""Independent referee check (Monte-Carlo-free transfer operator, own discretisation).
Given Z_N=n, sample n uniforms on [0,L] directly (no coupling) and compare the barrier
log-probabilities with an unconditioned Poisson environment: both the law (mean, sd) and,
in the coupling, the log-ratio, for sigma=1.5, n1 = n, L = n + A sqrt(n).
Also checks the pathwise curve bound of Lemma 1."""
import numpy as np
from math import erf
SIG=1.5
def logp(w,dx=0.1):
    n=len(w)-1; M=int((7*np.sqrt(n)*SIG+40)/dx); R=int((6*SIG)/dx)+1
    k=np.arange(-R,R+1)*dx
    ker=np.exp(-k*k/(2*SIG**2)); ker/=ker.sum()
    H=10*SIG
    # absolute position grid shifted with the wall: x = H + w_j - i*dx
    nf=1<<int(np.ceil(np.log2(M+4*R+400)))
    p=np.zeros(M); p[int(round(H/dx))]=1; lg=0; Fk=np.fft.rfft(ker,nf)
    frac=0.0
    for j in range(1,n+1):
        s=(w[j]-w[j-1])/dx+frac; i=int(round(s)); frac=s-i   # wall moves up by i cells
        q=np.fft.irfft(np.fft.rfft(p,nf)*Fk,nf)[:M+2*R]      # q[m] <-> index m-R
        idx=np.arange(M)-i+R
        p=np.where((idx>=0)&(idx<M+2*R),q[np.clip(idx,0,M+2*R-1)],0); p=np.maximum(p,0)
        t=p.sum(); lg+=np.log(t); p/=t
    d=np.arange(M)*dx; sel=(d>=10*SIG)&(d<=11*SIG)
    return lg+np.log(p[sel].sum())
rng=np.random.default_rng(77)
for n in (100,400,1600):
    for A in (-2,0,2):
        r=[];u=[];c=[];cv=0
        for _ in range(16):
            t=np.concatenate([[0],np.cumsum(rng.exponential(size=n+1))]); L=n+A*np.sqrt(n)
            j=np.arange(n+1); W=t[:n+1]-j; w=L/t[n+1]*t[:n+1]-j
            a=logp(W); r.append(logp(w)-a); u.append(a)
            c.append(logp(np.concatenate([[0],np.sort(rng.uniform(0,L,n))])-j))
            d=w-W; d=d-d[-1]*j/n; s=np.minimum(j,n-j)[1:-1]
            cv=max(cv,np.max(abs(d[1:-1])/s**(1/6)))
        print(n,A,"uncond mean %.2f sd %.2f | direct cond mean %.2f sd %.2f | logratio mean %.2f max %.2f | curve const %.2f"%(np.mean(u),np.std(u),np.mean(c),np.std(c),np.mean(r),np.max(np.abs(r)),cv),flush=True)
