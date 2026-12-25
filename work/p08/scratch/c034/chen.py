import numpy as np
L=np.longdouble
N=6000; M=int(N*2.2)+400
# trapezoid on tanh-free: Gauss-Legendre in phi, refined by Newton in long double
x,_=np.polynomial.legendre.leggauss(2) if False else (None,None)
k=np.arange(1,M+1); x=np.cos(np.pi*(k-0.25)/(M+0.5)).astype(L)
for _ in range(4):
    p0=np.ones(M,L);p1=x.copy()
    for m in range(1,M): p0,p1=p1,((2*m+1)*x*p1-m*p0)/L(m+1)
    dp=M*(x*p1-p0)/(x*x-1); x=x-p1/dp
W=2/((1-x*x)*dp*dp)
h=L('1.5707963267948966192313216916397514'); f=x*h; X=np.sin(f); w=W*h*np.cos(f)*np.where(f==0,1,f/X)
def run(w):
    p0=np.zeros(M,L);p1=np.ones(M,L);p1/=np.sqrt((w*p1*p1).sum()); b=L(0); B=[]
    for n in range(1,N+1):
        q=X*p1-b*p0; b=np.sqrt((w*q*q).sum()); B.append(b*b); p0,p1=p1,q/b
    a=[L(-1)]
    for n in range(1,N+1): a.append(4*B[n-1]/(1-a[-1])-1)
    return a
pi2=L(np.pi)**2
leg=run(W*h*np.cos(f)); a=run(w)
print("legendre err",max(abs(float(leg[n]+1/L(2*n+1))) for n in range(1,N+1)))
pr=None
for n in [50,100,200,400,800,1600,3000,6000]:
    C=float((a[n]+1/L(2*n+1))*L(n)**2-np.log(L(n))/pi2)
    print(n,C, None if pr is None else (C-pr[1])*n/np.log(n)); pr=(n,C)
ns=[100,200,400,800,1600,3200,5000]
A=np.array([[1]+[np.log(n)**j/n for j in range(3)]+[np.log(n)**j/n**2 for j in range(3)] for n in ns],float)
y=np.array([float((a[n]+1/L(2*n+1))*L(n)**2-np.log(L(n))/pi2) for n in ns])
print("fit C, then 1/n*(1,log,log2):",np.linalg.solve(A,y))
print("test: alpha_{n-1} = -1/(2n+1+4*S_n); S_n - log(n)/pi^2 - C_lin, scaled by n and n/log n")
for n in [100,400,1600,5000]:
    S=float((-1/a[n]-(2*n+1))/4-np.log(L(n))/pi2)-0.08225251457
    print(n,S,S*n,S*n/np.log(n))
