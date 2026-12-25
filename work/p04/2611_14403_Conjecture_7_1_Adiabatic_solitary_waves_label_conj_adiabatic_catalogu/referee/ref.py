# Independent referee check, N=1. Fourier grid, own recursion, own identity test, direct v-equation test.
import numpy as np
from math import gamma
def setup(p,beta,om=1.0,L=40.,n=512):
    x=(np.arange(n)-n//2)*(2*L/n); k=np.fft.fftfreq(n,2*L/n)*2*np.pi
    F=np.fft.fft(np.eye(n),axis=0); D2=np.real(np.fft.ifft(-(k**2)[:,None]*F,axis=0))
    R=((p+1)*om/2)**(1/(p-1))*np.cosh((p-1)*np.sqrt(om)*x/2)**(-2/(p-1))
    return x,k,D2,R
def gcoef(z,p,J):
    # coefficients in e=1/s of |1+z|^{p-1}(1+z), z list of complex arrays z[0..J], z[0]=0
    # = (1+z)^{(p+1)/2} (1+zbar)^{(p-1)/2}
    def powser(z,al):
        u=[np.ones_like(z[0])]+[None]*J
        for m in range(1,J+1):
            u[m]=sum((al*j-(m-j))*z[j]*u[m-j] for j in range(1,m+1))/m
        return u
    A=powser(z,(p+1)/2); B=powser([np.conj(q) for q in z],(p-1)/2)
    return [sum(A[i]*B[m-i] for i in range(m+1)) for m in range(J+1)]
def build(p,beta,J,om=1.0):
    x,k,D2,R=setup(p,beta,om); n=len(x); h=x[1]-x[0]
    kap=1-2*beta; c=beta*(1-beta)/(4*kap**2)
    I=np.eye(n); Lp=-D2+np.diag(om-p*R**(p-1)); Lm=-D2+np.diag(om-R**(p-1))
    dR=np.real(np.fft.ifft(1j*k*np.fft.fft(R)))
    PLp=Lp+np.outer(dR,dR)*h; PLm=Lm+np.outer(R,R)*h
    sp=lambda g:np.linalg.solve(PLp,(g+np.r_[g[0],g[1:][::-1]])/2)
    sm=lambda g:np.linalg.solve(PLm,g)
    ip=lambda f,g:np.sum(f*g)*h
    a=[R]+[0*R]*(J+1); b=[0*R]*(J+2); th=[0.]*(J+2); LR=sp(R)
    def G(j):
        z=[0j*R]+[(a[i]+1j*b[i])/R if i<j else 0j*R for i in range(1,j+1)]
        return R**p*gcoef(z,p,j)[j]
    def rhsb(j): 
        return -(j-1)*a[j-1]-sum(th[i]*b[j-i] for i in range(2,j-1))+c*x**2*b[j-2]+G(j).imag
    maxsolv=0
    for j in range(2,J+1):
        r=rhsb(j); maxsolv=max(maxsolv,abs(ip(r,R))); b[j]=sm(r)
        al=sp((j-1)*b[j-1]+c*x**2*a[j-2]-sum(th[i]*a[j-i] for i in range(2,j-1))+G(j).real)
        a[j]=al; r=rhsb(j+1); th[j]=-ip(r,R)/(j*ip(LR,R)); a[j]=al-th[j]*LR
    return dict(x=x,k=k,h=h,R=R,a=a[:J+1],b=b[:J+1],th=th[:J+1],c=c,p=p,J=J,om=om,solv=maxsolv)
def A(M,s): return sum(s**-j*(M['a'][j]+1j*M['b'][j]) for j in range(M['J']+1))
def As(M,s): return sum(-j*s**(-j-1.)*(M['a'][j]+1j*M['b'][j]) for j in range(1,M['J']+1))
def nu(M,s): return M['om']+sum(M['th'][j]*s**-j for j in range(2,M['J']+1))
def nup(M,s): return sum(-j*M['th'][j]*s**(-j-1.) for j in range(2,M['J']+1))
def lap(M,w): return np.fft.ifft(-M['k']**2*np.fft.fft(w))
def f(w,p): return np.abs(w)**(p-1)*w
def Sp(M,s,w): return -lap(M,w)+nu(M,s)*w-f(w,M['p'])-M['c']/s**2*M['x']**2*w
def Err(M,s): return 1j*As(M,s)-Sp(M,s,A(M,s))
if __name__=="__main__":
    for p,beta in [(3,.2),(3,.4),(1.5,.3),(2.2,.25),(4,.1)]:
        M=build(p,beta,4); h=M['h']; no=lambda g:np.sqrt(np.sum(abs(g)**2)*h)
        S=[20.,40.,80.]; e=[no(Err(M,s)) for s in S]
        print("p",p,"beta",beta,"solv %.1e"%M['solv'],"theta",np.round(M['th'][2:],5),"residual slopes (expect 5)",[round(np.log2(e[i]/e[i+1]),2) for i in range(2)])
        # identity (13) with arbitrary delta (gauge-orthogonality not needed: gamma' treated as free number g)
        s=9.; ip=lambda u,v:np.real(np.sum(u*np.conj(v)))*h; x=M['x']
        rng=np.random.default_rng(1); d=.02*np.exp(-x**2/6)*(1+.5j*np.cos(x)-.3*x**2/6); g=.37
        def S_(s,w): return .5*ip(-lap(M,w),w)+nu(M,s)/2*ip(w,w)-np.sum(abs(w)**(p+1))*h/(p+1)-M['c']/s**2/2*ip(x*w,x*w)
        def FF(s,w): a=A(M,s); return S_(s,w)-S_(s,a)-ip(Sp(M,s,a),w-a)
        def rhs(s,w): return -1j*(Sp(M,s,w)+g*w)
        def rk(s,w,H,n=400):
            H/=n
            for _ in range(n):
                k1=rhs(s,w);k2=rhs(s+H/2,w+H/2*k1);k3=rhs(s+H/2,w+H/2*k2);k4=rhs(s+H,w+H*k3)
                w=w+H/6*(k1+2*k2+2*k3+k4); s+=H
            return w
        w=A(M,s)+d; H=2e-2
        lhs=(FF(s+H,rk(s,w,H))-FF(s-H,rk(s,w,-H)))/(2*H)
        a=A(M,s);E=Err(M,s);dS=Sp(M,s,w)-Sp(M,s,a)
        eta=1e-6
        fpd=(p+1)/2*abs(a)**(p-1)*d+(p-1)/2*np.where(abs(a)>1e-200,abs(a)**(p-3)*a**2,0)*np.conj(d)
        N=-(f(w,p)-f(a,p)-fpd); qp=-2*M['c']/s**3
        r=nup(M,s)/2*ip(d,d)-qp/2*ip(x*d,x*d)+ip(N,As(M,s))-ip(E,1j*dS)+g*(ip(As(M,s),w)-ip(E,1j*w))
        print("   identity (13): lhs %.8e rhs %.8e"%(lhs,r))
