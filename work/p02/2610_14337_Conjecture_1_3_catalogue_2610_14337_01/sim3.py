# Block Efron-Stein quantities, in units of s^2 = n^{-2/d}:
#  B1 = E Var_x( H(Y+x) | Y ), |Y|=n-1 ;  B2 = E Var_{x,x'}( H(Y+x+x') | Y ), |Y|=n-2.
# Rigorous: Var(H_n) <= n*B1 and Var(H_n) <= (n/2)*B2.
import numpy as np, sys, time
from sim2 import H
n=int(sys.argv[1]); N=int(sys.argv[2]); rng=np.random.default_rng(7*n+1)
for d in map(int,sys.argv[3:]):
    t=time.time(); h=[];b1=[];b2=[]
    for _ in range(N):
        P=rng.random((n,d)); Q=P.copy(); Q[0]=rng.random(d); R=Q.copy(); R[1]=rng.random(d)
        a=H(P,15); h.append(a); b1.append((a-H(Q,15))**2/2); b2.append((a-H(R,15))**2/2)
    s2=n**(-2/d); se=lambda b: np.std(b)/np.sqrt(N)/s2
    print(f"n={n} d={d} N={N} n/pi^d={n/np.pi**d:.2g} Var/(n s^2)={np.var(h,ddof=1)/(n*s2):.4f} B1={np.mean(b1)/s2:.4f}+-{se(b1):.4f} B2={np.mean(b2)/s2:.4f}+-{se(b2):.4f} t={time.time()-t:.0f}",flush=True)
