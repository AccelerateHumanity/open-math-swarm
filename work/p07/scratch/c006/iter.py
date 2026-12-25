# inverse iteration R(psi)(t)=int_t^inf ((1/sinh s) int_0^s psi^2 sinh)^2 ds, Q-values and linearised spectrum
import numpy as np
def run(T,N,g=2.0):
    x=np.linspace(0,1,N+1); t=T*x**g
    sh=np.sinh(t); d=np.diff(t)
    cum=lambda y: np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*d)])
    def J(p): return cum(p*p*sh)
    def R(p):
        q=np.zeros_like(t); q[1:]=(J(p)[1:]/sh[1:])**2
        c=cum(q); tail=q[-1]/2
        return c[-1]-c+tail, q
    def I(y): return cum(y*sh)[-1]
    # A_T : psi = rho * 3|x'|/(1+|x|^2)^2 ~ rho^2/(1+r^2)^2 ~ 1/cosh^2 t up to factor
    p=1/np.cosh(t)**2
    out=[]
    dp=2*np.sinh(t)/np.cosh(t)**3
    # Q(A)=sqrt(2pi) * I(|psi'|^1.5)/I(psi^3)^.5
    s2=np.sqrt(2*np.pi)
    out.append(s2*I(dp**1.5)/I(p**3)**.5)
    for k in range(14):
        # odd iterate: curl U=|A|A, U = grad-type of next potential: |U|=|phi'|^{1/2}/rho with phi=R(p)
        phi,q=R(p)
        out.append(s2*I(p**3)/I(q**1.5)**.5)
        out.append(s2*I(q**1.5)/I(phi**3)**.5)
        p=phi/I(phi**3)**(1/3)
    # fixed point scaling: R(c p)=c^4R(p); c^3=p/R(p)
    phi,q=R(p); c=(p[0]/phi[0])**(1/3); p=c*p
    # linearisation  eta-> int_t^inf 2 J dJ/sinh^2,  dJ=2int psi eta sinh
    Jp=J(p); M=len(t)
    w=np.zeros(M); w[1:]+=d/2; w[:-1]+=d/2
    k=np.zeros(M); k[1:]=2*Jp[1:]/sh[1:]**2*w[1:]
    # K(t,s)=G(max(t,s))*2psi sinh w ; symmetrise
    G=np.cumsum(k[::-1])[::-1]
    idx=np.arange(M); mx=np.maximum.outer(idx,idx)
    m=np.sqrt(2*p*sh*w); A=m[:,None]*G[mx]*m[None,:]; 
    ev=np.linalg.eigvalsh(A)[::-1][:4]
    return p[0],out,ev
for T,N in ((12,1500),(18,2500)):
    a,o,ev=run(T,N); print(T,N,a,ev); print(np.round(o[:14],6),o[-1]); L=o[-1]; e=np.array(o[:12])-L; print(e[1:]/e[:-1])
