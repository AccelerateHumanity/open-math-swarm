import numpy as np,json,math,os,glob
from two import go
out={}
def rnd(seqs,n):  # seqs list of arrays; return best (a,ints,c)
    b=None
    for a in (100,200,500,1000):
        f=a/max(abs(s).max() for s in seqs)
        z=[np.rint(s*f).astype(int) for s in seqs]; m=len(z[0])
        P=[sum(int((s*np.roll(s,-k)).sum()) for s in z) for k in range(m)]
        c=P[0]-sum(map(abs,P[1:])); r=n/math.sqrt(c)*a/math.sqrt(n)
        if b is None or r<b[0]-0.0015: b=(r,a,[s.tolist() for s in z],c)
    return b
rng=np.random.default_rng(3); R=lambda N,n:(1.125*N**.5-1)/n**.5
for n,t in ((146,R(293,292)*1.0),(238,min(R(477,476),R(478,476)))):
    if not os.path.exists(f"two_{n}.npy"):
        b,x=go(n//2,400,rng,(150,1000,6000),t-.004,False); print(n,b,t); np.save(f"two_{n}.npy",x*n**.5)
for f in sorted(glob.glob("two_*.npy")):
    n=int(f[4:-4]); r=rnd(list(np.load(f)),n); out["T%d"%n]=r; print(n,r[0],r[1])
for f in sorted(glob.glob("circ_*.npy")):
    n=int(f[5:-4]); r=rnd([np.load(f)],n); out["C%d"%n]=r; print("circ",n,r[0],r[1])
A=np.load("best_21.npy");A=A/abs(A).max()
for a in (100,200,1000):
    Z=np.rint(A*a).astype(int);G=Z@Z.T;c=min(2*G[i,i]-abs(G[i]).sum() for i in range(21));print("dense21",a,21**.5/math.sqrt(c)*a)
    if a==200: out["D21"]=(0,a,Z.tolist(),int(c))
json.dump(out,open("flats.json","w"),default=float)
