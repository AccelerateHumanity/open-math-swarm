"""Numerical sanity checks of the steps in writeup.md (evidence only, not part of the proof)."""
import numpy as np, itertools, math
rng=np.random.default_rng(1)
def corners(K,t):
    p=np.zeros(1); s=1.0
    for k in K:
        d=(np.arange(k)[:,None]+t*np.arange(k)[None,:]).ravel()/k
        p=(p[:,None]+s*d[None,:]).ravel(); s/=k*k
    return np.sort(p),s
def length(K,t):
    p,s=corners(K,t); w=s*(1+t)
    return np.minimum(np.diff(p),w).sum()+w
def rho(u,t): return np.clip(np.minimum(np.minimum(1,u/t),(1+t-u)/t),0,None)
def density(K,t,x):
    p,s=corners(K,t); w=s*(1+t); f=np.zeros(len(x))
    lo=np.searchsorted(p,x-w); hi=np.searchsorted(p,x,side='right')
    for a in range(int((hi-lo).max())):
        i=lo+a; m=i<hi; f[m]+=rho((x[m]-p[i[m]])/s,t)
    return f
# 1. |pi_t G_n(K)| <= |pi_t G(window)| for every window
bad=0
for _ in range(3000):
    n=rng.integers(2,5); K=[int(v) for v in rng.integers(2,7 if n<4 else 5,n)]; t=rng.random()
    L=length(K,t)
    for a in range(n):
        for b in range(a+1,n+1): bad+= L>length(K[a:b],t)+1e-9
print("window bound violations",bad)
# 2. I_n = int f/(1+f): random slopes, large levels
for K in ([30,30],[100,8],[12,2,12],[60,2,4],[6,6,6]):
    out=[]
    for t in rng.uniform(.1,1,12):
        x=rng.random(200000)*(1+t); r=[]
        for n in range(len(K)+1):
            f=density(K[:n],t,x); r.append((1+t)*np.mean(f/(1+f)))
        out.append(r)
    out=np.array(out); print(K,"mean I_n",out.mean(0).round(3),"max increase",np.diff(out,axis=1).max().round(4))
# 3. Fourier coefficient on J against the main term nu_m A_m (one parent square, one further level k2)
for k in (100,400,1600):
    errs=[]
    for _ in range(6):
        t=rng.uniform(.2,1); L=int(k**.5); y=rng.uniform(0,1+t-L/k); k2=2
        j=np.arange(k); 
        ch=[]
        for jj in j:
            i=np.arange(max(0,math.floor(k*y-t*jj)-2),min(k,math.ceil(k*y+L-t*jj)+3)); ch.append((i+t*jj)/k)
        ch=np.concatenate(ch); pp,ss=corners([k2],t)
        x=y+(np.arange(20*k*L//10*2)+.5)/(20*k*L//10*2)*L/k
        P=np.sort((ch[:,None]+pp[None,:]/k**2).ravel()); s=ss/k**2; w=s*(1+t)
        lo=np.searchsorted(P,x-w); hi=np.searchsorted(P,x,side='right'); g=np.zeros(len(x))
        for a in range(int((hi-lo).max())):
            q=lo+a; msk=q<hi; g[msk]+=rho((x[msk]-P[q[msk]])/s,t)
        uc=y+L/(2*k); JQ=j[(k*uc-t*j>=0)&(k*uc-t*j<=k)]
        for m in (0,1,2,3,k//26):
            c=np.mean(g*np.exp(-2j*np.pi*m*k*x))
            u=np.linspace(0,1,2001); tri=np.exp(-2j*np.pi*m/k*np.add.outer(pp,np.linspace(0,ss*(1+t),2001)))
            wt=rho(np.linspace(0,1+t,2001),t); nu=(tri*wt).sum()/wt.sum()/len(pp)
            errs.append(abs(c-nu*np.exp(-2j*np.pi*m*t*JQ).sum()/k))
    print("k",k,"max |coef-main|",max(errs).__round__(4),"times sqrt k",round(max(errs)*k**.5,2))
# 4. fluctuation lemma: adversarial minimum over configurations of max_m |A_m|
for k in (200,800,3200):
    res=[]
    for t in rng.random(8):
        best=9; m=np.arange(1,k//26+1)
        for _ in range(1500):
            N=rng.integers(1,4); A=0
            for q in range(N):
                h=rng.integers(k//10,k+1); p=rng.integers(0,k-h+1); th=rng.random() if q else 0
                num=np.exp(-2j*np.pi*m*(th+t*p))*(1-np.exp(-2j*np.pi*((m*t*h)%1)))/(1-np.exp(-2j*np.pi*((m*t)%1)))
                A=A+num/k
            best=min(best,abs(A).max())
        res.append(best)
    print("k",k,"min over random configs of max|A_m|, 8 slopes:",np.round(sorted(res),3))
