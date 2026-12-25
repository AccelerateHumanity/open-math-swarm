# scan of periodic f with f(-x)=-f(x) or f(x+P/2)=-f(x): then R(-f)=R(f), so |R(f)| is the joint number of radii
import numpy as np
def radii(fv,P,nx=240):
    N=len(fv); d=P/N   # fv = midpoint samples on [0,P)
    F=np.concatenate([[0],np.cumsum(np.tile(fv-fv.mean(),5))*d])  # 5 periods
    M=N; rr=np.arange(1,int(1.0*N)+1); res=[]
    for i in np.linspace(0,N-1,nx).astype(int):
        c=2*N+i; A=(F[c+rr]-F[c-rr])/(2*rr*d); k=A.argmax(); f0=(fv[i-1]+fv[i])/2-fv.mean()
        if A[k]-f0>1e-4: res.append(rr[k]*d)
        elif A[k]-f0>-1e-4: pass
        else: res.append(0.)
    s=np.sort(res); cl=[]
    for v in s:
        if cl and v-cl[-1][1]<0.03: cl[-1][1]=v; cl[-1][2]+=1
        else: cl.append([v,v,1])
    return cl
N=20000
def mid(P): return (np.arange(N)+.5)*P/N
def fam1(phi,e):
    P=2*np.pi+2*phi; x=mid(P); y=(x+P/2)%P-P/2; a=abs(y)
    v=np.sin(a-phi); return np.sign(y)*np.where(a<e,np.sin(e-phi)*np.sin(np.pi*a/2/e),v),P
def fam2(L,e):
    P=2*L; x=mid(P); y=(x+L/2)%P-L/2; s=np.where(y<L/2,1,-1); y=np.where(y<L/2,y,y-L)
    v=np.cos(y); b=abs(y)>L/2-e
    t=np.cos(L/2-e)*np.sin(np.pi/2*(L/2-abs(y))/e)
    return s*np.where(b,t,v),P
if __name__=='__main__':
    for phi in (-1,-.7,-.5,-.3,-.2,-.1,.1,.2,.3,.4,.5,.6,.8,1.,1.2,1.4):
        f,P=fam1(phi,.03); print('odd phi',phi,[(round(a,3),round(b,3),n) for a,b,n in radii(f,P)],flush=True)
    for L in (1,1.5,2,2.4,2.7,2.9,3,3.3,3.5,3.8,4.2,4.6,5,5.5,6):
        f,P=fam2(L,.03); print('half L',L,[(round(a,3),round(b,3),n) for a,b,n in radii(f,P)],flush=True)
