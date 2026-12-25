# REAL scalars, p near 2 (the range left open by route C): structured and larger matrices.
# value = log(||B||_{2->p}/||B||_{S_r})/(1/p-1/2); the inner maximum is a heuristic LOWER bound, so positive = no counterexample.
import numpy as np, itertools, sys, time
from search import val, run
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
def V(B,p,K=3000):
    X=rng.standard_normal((B.shape[1],K));X/=np.linalg.norm(X,axis=0)
    return val(B/np.linalg.norm(B),X,p,2000)[1].max()
def spec(S,name,out):
    w,U=np.linalg.eigh(S); 
    lev=np.unique(np.round(w,8))
    for l in lev[:-1]:
        for nm,I in (("low",w<=l+1e-7),("high",w>l+1e-7)):
            for p in (1.5,1.75,1.95,1.999): out.append((V(U[:,I],p),name,nm,int(I.sum()),len(S),p))
    for p in (1.5,1.75,1.95,1.999):
        for t in (.3,1,3):
            e=np.exp(t*(w-w.max())*(2-p)/p/2/max(1e-9,w.std())); out.append((V(U*e,p),name,"gibbs%g"%t,len(S),len(S),p))
out=[]
def cyc(q,R): 
    M=np.zeros((q,q)); 
    for i in range(q):
        for r in R: M[i,(i+r)%q]=1
    return M
def inc(edges,v):
    M=np.zeros((len(edges),v))
    for k,(a,b) in enumerate(edges): M[k,a]=1;M[k,b]=-1
    return M@M.T
def kn(v): return list(itertools.combinations(range(v),2))
G={}
for q in (3,5,7,9,11,13): G["C%d"%q]=cyc(q,[1,q-1])
for q in (5,13,17): G["Paley%d"%q]=cyc(q,sorted({x*x%q for x in range(1,q)}))
for v in (3,4,5,6,7): G["cutK%d"%v]=inc(kn(v),v); G["lineK%d"%v]=abs(inc(kn(v),v))
P=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
G["cutPetersen"]=inc(P,10);G["linePetersen"]=abs(inc(P,10)); A=np.zeros((10,10))
for a,b in P:A[a,b]=A[b,a]=1
G["Petersen"]=A
for m,name in ((3,"E3"),(4,"D4")):
    R=np.array([x for x in itertools.product((-1,0,1),repeat=m) if any(x) and next(c for c in x if c)>0],float);R/=np.linalg.norm(R,axis=1)[:,None];G[name]=R@R.T
for q in (3,5,7): G["J%d"%q]=np.ones((q,q))
if sys.argv[1]=="0":
    for k in G: spec(G[k],k,out)
    out.sort(key=lambda t:t[0]); print("cases",len(out)); [print("%.5f"%o[0],*o[1:]) for o in out[:25]]
else:
    m={}
    while time.time()-t0<T:
        n=int(rng.integers(8,21)); d=int(rng.integers(max(2,int(.4*n)),n)); p=float(rng.choice([1.5,1.7,1.9,1.99]))
        v,B=run(n,d,p,False,rng,B=np.linalg.qr(rng.standard_normal((n,d)))[0],K=300,steps=150)
        m.setdefault(p,[]).append(v)
        if v<-1e-6: print("NEG",n,d,p,v,flush=True); np.save("/root/lab/tmp/negS.npy",B)
    for p in m: print(p,len(m[p]),"min",min(m[p]),"median",np.median(m[p]))
