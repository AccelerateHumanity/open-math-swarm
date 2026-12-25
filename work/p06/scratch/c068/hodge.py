"""Hill climb: nu_k(G) - nu_{k-1}(G) for complexes; k=1 clique complexes, k=2 3-graphs with full 2-skeleton restricted by H."""
import numpy as np, itertools, random, sys, time
def lam(faces, sub):
    if not faces: return 0.
    ix={s:i for i,s in enumerate(sub)}
    M=np.zeros((len(sub),len(faces)))
    for j,f in enumerate(faces):
        for t in range(len(f)): M[ix[f[:t]+f[t+1:]],j]=(-1)**t
    return np.linalg.svd(M,compute_uv=False)[0]**2
def val(F,n,k):
    # F=set of k-faces (size k+1); close up: (k+1)-faces all filled
    Fk=sorted(F); Fs=set(F)
    up=[c for c in itertools.combinations(range(n),k+2) if all(c[:t]+c[t+1:] in Fs for t in range(k+2))]
    if not up: return -9
    dn=sorted({f[:t]+f[t+1:] for f in Fk for t in range(k+1)})
    return lam(up,Fk)-lam(Fk,dn)
T=time.time(); lim=float(sys.argv[1]); rng=random.Random(int(sys.argv[2])); best={}
while time.time()-T<lim:
    k=rng.choice([1,1,2,2,3]); n=rng.randint(k+3,{1:9,2:8,3:7}[k])
    A=list(itertools.combinations(range(n),k+1)); p=rng.uniform(.3,.9)
    F={a for a in A if rng.random()<p}
    if not F: continue
    v=val(F,n,k); st=0
    while st<120 and time.time()-T<lim:
        G=F^set(rng.sample(A,rng.choice([1,1,2])))
        if not G: continue
        w=val(G,n,k)
        if abs(w)<1e-9: st+=10; 
        if w>v+1e-12 and w<-1e-9 or w>1e-7: F,v,st=G,w,0
        else: st+=1
        if v>1e-7: print("COUNTEREXAMPLE",k,n,v,sorted(F),flush=True); sys.exit()
    best.setdefault((k,n),[]).append(v)
for key in sorted(best): print(key,len(best[key]),max(best[key]))
