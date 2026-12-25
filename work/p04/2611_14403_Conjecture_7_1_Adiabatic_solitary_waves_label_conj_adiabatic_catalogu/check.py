# 1D (even) numerical check of profile A (order J), residual slope, F' identity, and backward stability.
import numpy as np, sys
from numpy.fft import fft,ifft,fftfreq
def run(p,beta,om=1.0,J=6,L=40.,n=768):
    y=(np.arange(n)-n//2)*(2*L/n); dy=y[1]-y[0]; k=2*np.pi*fftfreq(n,dy)
    F=np.fft.fft(np.eye(n),axis=0); D2=np.real(np.fft.ifft((-(k**2))[:,None]*F,axis=0))
    R=(om*(p+1)/2)**(1/(p-1))*np.cosh((p-1)/2*np.sqrt(om)*y)**(-2/(p-1))
    ip=lambda a,b: np.real(np.sum(a*np.conj(b)))*dy
    kap=1-2*beta; c=beta*(1-beta)/(4*kap**2)
    print(f"p={p} beta={beta} c={c:.4f} |ground state residual|={np.abs(D2@R-om*R+R**p).max():.1e}")
    I=np.eye(n); Lp=-D2+om*I-np.diag(p*R**(p-1)); Lm=-D2+om*I-np.diag(R**(p-1))
    # even subspace: add big penalty on odd part (y -> -y is index i -> -i mod n)
    idx=(-(np.arange(n)-n//2)+n//2)%n; Podd=(I-I[idx])/2
    Lpi=np.linalg.inv(Lp+50*Podd); r=R/np.sqrt(ip(R,R)); Lmi=np.linalg.inv(Lm+np.outer(r,r)*dy+50*Podd)
    VK=ip(Lpi@R,R); print("  <L+^-1 R,R> =",round(VK,5),"expected",round(-0.5*(2-(p-1)/2)/(p-1)*ip(R,R)/om,5))
    # coercivity on R^perp (even)
    Pp=I-np.outer(r,r)*dy; w=np.linalg.eigvalsh(Pp@(Lp+50*Podd)@Pp+50*np.outer(r,r)*dy); print("  min eig L+ on R^perp, even:",w[0])
    a={0:R.copy()};b={0:0*R}; th={}
    for j in (1,): a[1]=0*R;b[1]=0*R;th[1]=0.
    Rs=np.maximum(R,1e-300)
    def gser(upto):
        z=[ (a[j]+1j*b[j])/Rs if 0<j<len(a) else 0*R for j in range(upto+1)]
        def pw(z,e): # (1+z)^e truncated
            o=[np.ones(n,complex)]
            for m in range(1,upto+1):
                o.append(sum((e*i-(m-i))*z[i]*o[m-i] for i in range(1,m+1))/m)
            return o
        P=pw(z,(p+1)/2);Q=pw([np.conj(q) for q in z],(p-1)/2)
        return [R**p*sum(P[i]*Q[m-i] for i in range(m+1)) for m in range(upto+1)]
    for j in range(2,J+1):
        G=gser(j)[j]   # index j coefficient with a_j,b_j not yet included = nonlinear part
        base=(j-1)*b[j-1]+c*y**2*a[j-2]-sum(th[i]*a[j-i] for i in range(2,j-1))+G.real
        im=-(j-1)*a[j-1]-sum(th[i]*b[j-i] for i in range(2,j-1))+c*y**2*b[j-2]+G.imag
        if j>2: assert abs(ip(im,R))<1e-6*(1+np.abs(im).max()),(j,ip(im,R))
        b[j]=Lmi@im; b[j]-=ip(b[j],r)*r
        a0=Lpi@base; a[j]=a0; th[j]=0.
        G1=gser(j+1)[j+1]  # lower-order in imag eq j+1 ; a_j enters linearly only
        im1=-sum(th[i]*b[j+1-i] for i in range(2,j))+c*y**2*b[j-1]+G1.imag
        # want <-j*(a0-th L+^-1R)+im1, R>=0
        th[j]=(j*ip(a0,R)-ip(im1,R))/(j*VK)
        a[j]=a0-th[j]*(Lpi@R)
    A=lambda s,d=0: sum((a[j]+1j*b[j])*((-j)*s**(-j-1) if d else s**(-j)) for j in range(J+1))
    thp=lambda s:sum(th[j]*s**(-j) for j in range(2,J+1)); thpp=lambda s:sum(-j*th[j]*s**(-j-1) for j in range(2,J+1))
    Th=lambda s:sum(-th[j]*s**(1-j)/(j-1) for j in range(2,J+1))
    f=lambda z:np.abs(z)**(p-1)*z
    lap=lambda z: ifft(-(k**2)*fft(z)); q=lambda s:c/s**2
    dS=lambda z,s:-lap(z)+(om+thp(s))*z-f(z)-q(s)*y**2*z
    Err=lambda s:1j*A(s,1)-dS(A(s),s)
    ss=[10*2.**i for i in range(5)]; e=[np.sqrt(ip(Err(s),Err(s))) for s in ss]
    print("  theta_j",{j:round(th[j],5) for j in range(2,J+1)}); print("  residual",["%.1e"%x for x in e],"slopes",[round(np.log2(e[i]/e[i+1]),2) for i in range(4)],"expected ~",J+1)
    S=lambda z,s:0.5*ip(-lap(z),z)+0.5*(om+thp(s))*ip(z,z)-np.sum(np.abs(z)**(p+1))*dy/(p+1)-q(s)/2*ip(y*z,y*z)
    def dl(Z,s):
        w=Z*np.exp(-1j*(om*s+Th(s))); g=np.angle(np.sum(w*np.conj(A(s))));w=w*np.exp(-1j*g); return w,w-A(s),g
    Fun=lambda Z,s:(lambda w,d,g:S(w,s)-S(A(s),s)-ip(dS(A(s),s),d))(*dl(Z,s))
    def step(Z,s,h): # Strang, time s->s+h
        Z=ifft(np.exp(-1j*k**2*h/2)*fft(Z)); sm=s+h/2
        Z=Z*np.exp(1j*h*(np.abs(Z)**(p-1)+q(sm)*y**2)); return ifft(np.exp(-1j*k**2*h/2)*fft(Z))
    # identity F' = theta''/2|d|^2+|q'|/2|yd|^2 + <N,A_s> - <E,i(S'(w)-S'(A))> + g'(<A_s,w>-<E,iw>)
    s=12.; Z=(A(s)+0.05*np.exp(-(y/2)**2)*(1+.5j*np.cos(y)))*np.exp(1j*(om*s+Th(s)))
    h=1e-4; Zp=step(Z,s,h);Zm=step(Z,s,-h); num=(Fun(Zp,s+h)-Fun(Zm,s-h))/(2*h)
    w,d,g=dl(Z,s); gp=(np.angle(np.exp(1j*(dl(Zp,s+h)[2]-dl(Zm,s-h)[2]))))/(2*h)
    As=A(s,1);E=Err(s);AA=np.abs(A(s))+1e-300
    fpd=(p+1)/2*AA**(p-1)*d+(p-1)/2*AA**(p-3)*A(s)**2*np.conj(d); N=-(f(w)-f(A(s))-fpd)
    ex=thpp(s)/2*ip(d,d)+c/s**3*ip(y*d,y*d)+ip(N,As)-ip(E,1j*(dS(w,s)-dS(A(s),s)))+gp*(ip(As,w)-ip(E,1j*w))
    print("  F' numeric %.8e formula %.8e"%(num,ex))
    # backward stability from sn
    for sn in (20.,40.):
      for nm,init in (("A",A(sn)),("R",R.astype(complex))):
        Z=init*np.exp(1j*(om*sn+Th(sn))); s=sn; h=-2e-3; out=[]
        marks=[sn*x for x in (.75,.5,.35)]
        while s>marks[-1]+1e-9:
            Z=step(Z,s,h); s+=h
            if any(abs(s-m)<abs(h)/2 for m in marks):
                w,d,g=dl(Z,s); u=w-R; out.append((round(s,2),"dA=%.1e"%np.sqrt(ip(d,d)),"dR*s^2=%.2f"%(np.sqrt(ip(u,u))*s*s),"m=%.1e"%np.sqrt(ip(y*d,y*d))))
        print("  back from",sn,"start",nm,out)
for a in ((3.,.2),(3.,.4),(1.6,.3),(2.5,.3)): run(*a)
