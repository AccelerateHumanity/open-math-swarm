# F = -M log det X + phi(det X/(tr X)^2)-type perturbations: sup of |D3|/(2 D2^1.5) for f (diagonal H) and F (all H)
import numpy as np
def ser_mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(4)]
def ratio(M,coef,t,h1,h2,h3):
    # X=diag(1+t,1-t), H=[[h1,h3],[h3,h2]]
    a,c=1+t,1-t
    z=0*(t+h1)
    d=[a*c+z, a*h2+c*h1, h1*h2-h3*h3, z]
    tr=(h1+h2)/2
    inv2=[1/4+z, -2*tr/4, 3*tr**2/4, -4*tr**3/4]
    p=ser_mul(d,inv2)
    r=[1+z]+[d[k]/d[0] for k in (1,2)]+[z]
    L=[z, r[1], r[2]-r[1]**2/2, -r[1]*r[2]+r[1]**3/3]
    D2=-M*2*L[2]; D3=-M*6*L[3]
    q=[1+z,z,z,z]
    for co in coef:
        q=ser_mul(q,p); D2=D2+co*2*q[2]; D3=D3+co*6*q[3]
    return D2,D3
def sup(M,coef,full,n=81):
    t=np.sort(np.concatenate([np.linspace(0,.98,n),1-np.logspace(-6,-1.7,8)]))
    th=np.linspace(0,np.pi,241)[:-1]
    if full:
        ph=np.linspace(0,np.pi/2,60)[:-1]
        T,A,P=np.meshgrid(t,th,ph,indexing='ij')
    else:
        T,A=np.meshgrid(t,th,indexing='ij');P=0*T
    x,y=np.sqrt(1+T),np.sqrt(1-T)
    u1,u2,u3=np.cos(P)*np.cos(A),np.cos(P)*np.sin(A),np.sin(P)/2**.5
    D2,D3=ratio(M,coef,T,u1*x*x,u2*y*y,u3*x*y)
    if D2.min()<=0: return np.inf,None
    R=abs(D3)/2/D2**1.5; i=R.argmax(); return R.flat[i],tuple(np.round([T.flat[i],A.flat[i],P.flat[i]],3))
if __name__=="__main__":
    for M in (1.02,1.1,1.25,1.5,2,3):
      for name,basis in (('p',[1]),('p2',[0,1]),('p-2p2',[1,-2]),('p-4p2',[1,-4]),('p-3p2',[1,-3]),('p3',[0,0,1])):
        for sg in (1,-1):
            lo,hi=0,60*M
            for _ in range(30):
                m=(lo+hi)/2
                if sup(M,[sg*m*b for b in basis],False)[0]<=1: lo=m
                else: hi=m
            s=sup(M,[sg*lo*b for b in basis],True)
            print(M,name,sg,round(lo,4),s,flush=True)
