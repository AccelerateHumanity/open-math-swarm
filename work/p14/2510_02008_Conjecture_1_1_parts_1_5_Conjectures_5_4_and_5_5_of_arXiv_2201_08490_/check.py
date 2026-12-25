# Numerical check of every part of the conjecture and of the key lemma.
import mpmath as mp
mp.mp.dps=60
def f(n,z):
    a,b=mp.mpf(1),-z
    if n==0: return a
    for _ in range(n-1): a,b=b,-z*b-a
    return b
F=[0,1]
for i in range(100):F.append(F[-1]+F[-2])
for n in range(1,45):
    co=[0]*(n+1)
    for k in range(n//2+1): co[2*k]=(-1)**(n+k)*mp.binomial(n-k,k)
    co[n]-=F[n+1]
    r=mp.polyroots(co,maxsteps=2000,extraprec=600)
    real=[x for x in r if abs(mp.im(x))<1e-25]
    e=max(mp.re(x)**2/5+mp.im(x)**2 for x in r)
    sep=min([abs(x-y) for i,x in enumerate(r) for y in r[:i]] or [1])
    assert e<=1+mp.mpf(10)**-25 and sep>1e-3
    assert len(real)==2-n%2 and (n%2==0 or mp.re(real[0])<0)
    # conic test: smallest singular value of the 6-column conic matrix
    if 5<n<=16:
        M=mp.matrix([[mp.re(x)**2,mp.re(x)*mp.im(x),mp.im(x)**2,mp.re(x),mp.im(x),1] for x in r])
        s=mp.svd_r(M,compute_uv=False); print(n,'min sv',mp.nstr(min(s),5), 'ellipse max',mp.nstr(e,12))
# key lemma: |w|-1/|w| = p>1 implies |f_n(w+1/w)|>F_{n+1}  (n>=1, n!=2)
import random
random.seed(1)
bad2=0
for n in range(1,31):
    for _ in range(300):
        rho=mp.phi+mp.mpf(10)**random.uniform(-6,0); th=random.choice([random.uniform(0,6.3),mp.pi/2+mp.mpf(10)**random.uniform(-6,0)])
        w=rho*mp.expj(th); ok=abs(f(n,w+1/w))>F[n+1]
        if n==2: bad2+=not ok
        else: assert ok,(n,w)
print('all assertions passed; n=2 lemma failures (expected):',bad2)
