# stop-loss test: H_c(L)=int_V (|x|^2-c)_+ dx for unit-volume lattices; is BCC minimal for each c? and p-moments
import numpy as np, itertools
rng=np.random.default_rng(1)
N=20
u=(np.arange(N)+.5)/N
G=np.array(list(itertools.product(u,u,u)))
Z=np.array(list(itertools.product(range(-2,4),repeat=3)))
cs=np.linspace(.0,.46,24); ps=[1,1.25,1.5,2,3,4,8,16]
def red(B):
    # crude reduction of the rows
    for _ in range(50):
        ch=False
        for i in range(3):
            best=B[i];
            for a in (-1,0,1):
                for b in (-1,0,1):
                    v=B[i]+a*B[(i+1)%3]+b*B[(i+2)%3]
                    if v@v<best@best-1e-12:best=v;ch=True
            B[i]=best
        if not ch:break
    return B
def stat(B):
    B=red(np.array(B,float)); B/=abs(np.linalg.det(B))**(1/3)
    X=G@B; P=Z@B
    d=((X*X).sum(1)[:,None]-2*X@P.T+(P*P).sum(1)[None]).min(1)
    return np.concatenate([[np.maximum(d-c,0).mean() for c in cs],[(d**(p/2)).mean() for p in ps]])
bcc=stat([[1,0,0],[0,1,0],[.5,.5,.5]]);fcc=stat([[1,1,0],[1,0,1],[0,1,1]])
print('BCC',np.round(bcc,5));print('FCC-BCC',np.round(fcc-bcc,5))
m=np.full(len(bcc),9.);arg=[None]*len(bcc)
B0=np.array([[1,0,0],[0,1,0],[.5,.5,.5]])
for it in range(9000):
    e=rng.choice([.05,.15,.3,.6]); B=B0+e*rng.normal(size=(3,3))
    if it%3==0:B=np.array([[1,1,0],[1,0,1],[0,1,1.]])+e*rng.normal(size=(3,3))
    if abs(np.linalg.det(B))<.05:continue
    s=stat(B)-bcc
    for i in np.nonzero(s<m)[0]:m[i]=s[i];arg[i]=B
print('min excess by c');print(np.c_[cs,m[:len(cs)]].round(6))
print('min excess by p',list(zip(ps,m[len(cs):].round(6))))
