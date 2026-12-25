# numeric test of the actual discrete proof: follow curves and compare conjugacy data
import sys,math,numpy as np,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check import *
def test(name,t,n,phi,d):
    C=Cox(t,n,phi);f=C.f;els=C.elements();npos=C.N//2
    fd=C.id
    for _ in range(d): fd=C.mul(fd,f)
    mat=lambda p: C.R[list(p[:C.n])].T
    dual=np.linalg.inv(C.G);cnt=0;badr=0;badz=0;bads=0
    for w in els:
        x=C.mul(w,f);p=x;l=C.len(x);ok=True
        for i in range(2,d//2+1):
            p=C.mul(p,x)
            if C.len(p)!=i*l: ok=False
        if not ok: continue
        p=C.id
        for i in range(d): p=C.mul(p,x)
        if p!=fd: continue
        for m in range(2**C.n-1):
            I=[i for i in range(C.n) if m>>i&1]
            if {x[i] for i in I}!=set(I) or 2*(npos-C.len(C.long(I)))!=d*l: continue
            M=mat(x);P=[sum((dual[:,i] for i in range(C.n) if i not in I),np.zeros(C.n))]
            for j in range(d): P.append(M@P[-1])
            P=np.array(P[:d])
            # q_i , i mod 2d, step 1/2
            q=np.zeros((2*d,C.n))
            if d%2: 
                for j in range(d): q[2*j]=P[j]; q[(2*j+d)%(2*d)]=-P[j]
            else:
                r=np.array([P[j]-P[(j+d//2)%d] for j in range(d)])
                for j in range(d): q[2*j]=r[j]; q[2*j+1]=(r[j]+r[(j+1)%d])/2
            K=60;S=2*d*K
            Y=np.array([q[a//K]*(1-a%K/K)+q[(a//K+1)%(2*d)]*(a%K/K) for a in range(S)])
            F=np.fft.fft(Y,axis=0);fr=np.fft.fftfreq(S,1/S);om=2*np.pi/d
            al=[i for i in range(C.N) if any(abs(C.R[i][j])>1e-6 for j in range(C.n) if j not in I)]
            cnt+=1
            for steps in (0,.3,1,2,4,30):
                full=int(steps); mu=np.ones(S,complex)
                def A(a): return 1/(1-1j*a*om*fr)
                for _ in range(full): mu=mu*A(1)*A(-1)*(1+om**2)
                if steps!=full: mu=mu*A(steps-full)
                Z=np.real(np.fft.ifft(F*mu[:,None],axis=0))
                V=(C.R[al]@C.G@Z.T)
                sg=np.sign(np.where(abs(V)<1e-9,0,V))
                for row in sg:
                    nz=row[row!=0]; ch=(nz!=np.roll(nz,1)).sum()
                    if ch!=2 or (row==0).sum()>2: badz+=1
    print(name,d,'good (all, also extendable):',cnt,'curve failures',badz)
for a in [('A4','A',4,None,3),('A4','A',4,None,5),('2A4','A',4,[3,2,1,0],6),('A5','A',5,None,4),('A5','A',5,None,3),('D4','D',4,None,3),('3D4','D',4,[1,3,2,0],3),('3D4','D',4,[1,3,2,0],2),('B4','B',4,None,3),('2D4','D',4,[1,0,2,3],4),('H3','H',3,None,5),('2F4','F',4,[3,2,1,0],8),('A4','A',4,None,2)]: test(*a)
