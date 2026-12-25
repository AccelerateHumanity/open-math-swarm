from enum_lp import *
import time
def classes(n,pats):
    T=list(itertools.combinations(range(n),3)); ix={t:a for a,t in enumerate(T)}; seen=set(); reps=[]
    perms=list(itertools.permutations(range(n)))
    maps=[([ix[tuple(sorted(p[v] for v in t))] for t in T],p+(-1,)) for p in perms]
    for q in pats:
        if q in seen: continue
        reps.append(q)
        for m,p in maps:
            r=[0]*len(T)
            for a in range(len(T)): r[m[a]]=p[q[a]]
            seen.add(tuple(r))
    return reps
if __name__=="__main__":
  for n,cnt in ((4,2),(5,3)):
    t=time.time(); allp=set()
    for c in order_types(n,cnt):
        p=patterns(n,c); allp|=set(p); print(n,'order type patterns',len(p),time.time()-t,flush=True)
    R=classes(n,allp); print(n,'classes',len(R)); pickle.dump(R,open(f'/root/lab/tmp/pat{n}.pkl','wb'))
    if n==4: print(R)
    # realisability by sampling
    T=list(itertools.combinations(range(n),3)); S=set()
    rnd=np.random.default_rng(0)
    for _ in range(200000):
        P=rnd.normal(size=(n,2))*np.exp(rnd.normal(size=(1,2))*rnd.random()) if rnd.random()<.7 else np.cumsum(rnd.normal(size=(n,2))*np.exp(2*rnd.normal(size=(n,1))),0)
        pat=[]
        for t in T:
            v=-1
            for a in t:
                b,d=[x for x in t if x!=a]
                if (P[b]-P[a])@(P[d]-P[a])<0: v=a
            pat.append(v)
        S.add(tuple(pat))
    print('sampled classes',len(classes(n,S)))
