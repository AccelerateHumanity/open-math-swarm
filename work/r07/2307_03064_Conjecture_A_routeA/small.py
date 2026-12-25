# per size and type of Z (complex normal / real symmetric): best operator-norm ratio
from search import *
import pickle
r=np.random.default_rng(7)
for n in (3,4,5,6):
  for real in (1,0):
    best=(0,None); t0=time.time(); c=0
    while time.time()-t0<38:
        P=rnd(n,r,2 if real else c%2); c+=1
        for p in (4,16,64,256): P,f=lbfgs(P,'p',p,120)
        a=np.cumsum(P[2]**2);b=np.cumsum(P[3]**2);Z=(P[0]*P[1])@P[0].conj().T
        q=np.linalg.norm(a[:,None]*Z*b,2)/np.linalg.norm(Z*(a*b),2)
        if q>best[0]: best=(q,P)
    print(n,'real symmetric' if real else 'normal',c,best[0],flush=True)
    pickle.dump({'k1':best},open(f'/root/lab/tmp/small_{n}_{real}.pkl','wb'))
