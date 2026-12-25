# DP beta-_k = min_i G(b_{i-1}, b_{k-i}); is i=2 (Alt) always a minimiser? (arXiv 2608.19050 Conj 1.10)
import numpy as np
def G(p,q):
    p=np.asarray(p,float);q=np.asarray(q,float)
    m=(np.sqrt(p)+np.sqrt(q))**2; lo=m.copy(); hi=m+4*np.sqrt(m)+4
    def F(g):
        # roots of g x(1-x) - p(1-x) - q x = 0 : g x^2 -(g+p-q)x + p=0
        B=g+p-q; D=np.sqrt(np.maximum(B*B-4*g*p,0)); a=(B-D)/(2*g); b=(B+D)/(2*g)
        with np.errstate(divide='ignore',invalid='ignore'):
            t1=np.where(p>0,p*np.log(b/np.where(p>0,a,1)),0); t2=np.where(q>0,q*np.log((1-a)/np.where(q>0,1-b,1)),0)
        return g*(b-a)-t1-t2
    for _ in range(60):
        mid=(lo+hi)/2; f=F(mid)<1; lo=np.where(f,mid,lo); hi=np.where(f,hi,mid)
    return (lo+hi)/2
K=3000; b=np.zeros(K+1); b[1]=1; bad=[];mar=[]
for k in range(2,K+1):
    i=np.arange(1,k+1); v=G(b[i-1],b[k-i]); b[k]=v.min(); j=int(v.argmin())+1
    if v[1]>b[k]*(1+1e-11): bad.append((k,j,v[1]-b[k]))
    if k>4:
        w=np.delete(v,[1]); w=w[:-2] if k>5 else w   # mirror image i=k-1 removed below
        full=[(v[t-1]-v[1],t) for t in range(1,(k+1)//2+1) if t!=2]; mar.append((k,)+min(full))
print('violations',bad[:10],len(bad)); print([x for x in mar if x[0] in (5,6,7,8,9,10,20,50,100,300,1000,3000)])
x=np.linspace(1e-4,.9999,2000001); print('formula',((1+x)*(1-np.log(x))/(8*(1-x))).min())
for k in (100,300,1000,3000): print(k,b[k]/k**2,(np.sqrt(b[k])-np.sqrt(b[k//2])-(k-k//2)*np.sqrt(.48829))/np.log(2))
