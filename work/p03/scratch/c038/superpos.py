# Count sign changes of d_m = a_{m+1}-a_m, a_m = Lambda^{(2m)}(1/2,chi) up to positive const,
# a_m = int_1^inf theta(t) (log t /2)^{2m} w(t) dt, w=t^{-3/4} (even) or t^{-1/4} (odd).
import numpy as np, sys
from sympy import factorint
def is_fund(D):
    if D==1: return False
    if D%4==1:
        f=factorint(abs(D)); return all(e==1 for e in f.values())
    if D%4==0:
        m=D//4
        if m%4 in (2,3):
            f=factorint(abs(m)); return all(e==1 for e in f.values())
    return False
def kron(D,n):
    from sympy.functions.combinatorial.numbers import jacobi_symbol
    # Kronecker symbol (D/n), n>0
    r=1
    while n%2==0:
        n//=2
        if D%2==0: return 0
        r*= 1 if D%8 in (1,7) else -1
    if n==1: return r
    return r*jacobi_symbol(D%n,n)
M=int(sys.argv[2]) if len(sys.argv)>2 else 40
Dmax=int(sys.argv[1])
# quadrature in u=log t on [0,Umax] Gauss-Legendre pieces
def analyze(D):
    N=abs(D); odd = D<0
    # cutoff: theta ~ e^{-pi t/N}; need t up to ~ N*(something). peak for m=M at e^u ~ 2MN/(pi u)
    Umax=np.log(N*(4*M+60)/np.pi)+1.0
    xg,wg=np.polynomial.legendre.leggauss(64)
    nseg=400
    edges=np.linspace(0,Umax,nseg+1)
    us=[];ws=[]
    for a,b in zip(edges[:-1],edges[1:]):
        us.append((b-a)/2*xg+(a+b)/2); ws.append((b-a)/2*wg)
    u=np.concatenate(us); wq=np.concatenate(ws)
    t=np.exp(u)
    nmax=int(np.sqrt(N*40/np.pi))+2
    ch=np.array([kron(D,n) for n in range(1,nmax+1)],dtype=float)
    n=np.arange(1,nmax+1,dtype=float)
    coef = ch*n if odd else ch
    th=np.zeros_like(t)
    for k in range(nmax):
        if coef[k]!=0:
            th+=coef[k]*np.exp(-np.pi*n[k]**2*t/N)
    w = t**(-0.25) if odd else t**(-0.75)
    base=th*w*t*wq  # dt = t du
    L=u/2
    # use logs to avoid overflow: compute a_m scaled
    a=[]
    with np.errstate(divide='ignore'):
        logL=np.log(np.where(L>0,L,1e-300))
    for m in range(M+1):
        a.append(np.sum(base*np.exp(2*m*logL)))
    a=np.array(a)
    d=np.sign(np.diff(a))
    ch_=int(np.sum(d[1:]!=d[:-1]))
    thneg = np.any(th[t<=2*N]<0)
    return ch_, d, a, thneg
res={}
for D in range(-Dmax,Dmax+1):
    if D==0 or not is_fund(D): continue
    c,d,a,tn=analyze(D)
    if c>=2 or (tn and c>=1) or (D in (-163,-67,1597)):
        print(D, 'changes',c,'theta_neg',tn, ''.join('+' if x>0 else '-' for x in d), 'a0..3',a[:4], flush=True)
