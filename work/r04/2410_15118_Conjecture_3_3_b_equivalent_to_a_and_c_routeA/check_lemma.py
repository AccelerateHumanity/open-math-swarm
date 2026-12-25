# sanity checks of the complex theorem (Monte Carlo) and of the failure of its real analogue with independent signs (exact)
import numpy as np, itertools
rng=np.random.default_rng(0)
t=np.exp(np.linspace(-20,8,200001)); print("scalar ineq min slack",(1.5*(t-1)+.25*(t-1)**2-(t+.5)*np.log(t)).min())
z=[]
for _ in range(300):
    k=rng.integers(1,8);c=np.abs(rng.standard_normal(k))**rng.integers(1,4)*np.exp(rng.normal()-1);p=rng.uniform(1,2);r=(c**2).sum()
    v=np.abs(1+np.exp(2j*np.pi*rng.random((100000,k)))@c)**p; z.append((v.mean()-(1+r)**(p-1))/(v.std()/316+1e-12))
print("Lemma 1: min z-score over 300 cases",min(z))
g=[];w=[];real=[]
for _ in range(400):
    n=rng.integers(2,9);d=rng.integers(1,n+1);p=rng.uniform(1,2);cx=rng.random()<.5
    G=rng.standard_normal((n,d))+(1j*rng.standard_normal((n,d)) if cx else 0)
    if rng.random()<.5: G=np.linalg.qr(G)[0]
    T=G@G.conj().T; tr=(np.linalg.eigvalsh(T).clip(0)**p).sum()
    v=(np.abs(np.exp(2j*np.pi*rng.random((40000,n)))@T.T)**p).sum(1); g.append(v.mean()/tr-1); w.append(g[-1]/(v.std()/200/tr+1e-12))
    if not cx: real.append((np.abs(np.array(list(itertools.product([1,-1],repeat=int(n))))@T)**p).sum(1).mean()/tr-1)
print("Lemma 2: min relative excess",min(g),"min z-score",min(w)); print("same with independent real signs (exact): min relative excess",min(real))
