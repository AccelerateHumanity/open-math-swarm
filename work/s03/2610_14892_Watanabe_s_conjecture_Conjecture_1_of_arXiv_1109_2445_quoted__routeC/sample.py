"""Random integer multiplicities; checks P(x_i in x(T)) >= E|x(T)|/q (and weighted forms w_m(t)=(q-t)^m-(q-t-1)^m) for all i,T."""
import numpy as np,sys,itertools,time
k,q,secs,seed=map(int,sys.argv[1:5]); rng=np.random.default_rng(seed)
parts=[]
def rec(i,a,b):
    if i==k: parts.append(tuple(a)); return
    for c in range(min(b+1,q)): rec(i+1,a+[c],max(b,c+1))
rec(0,[],0)
parts=np.array(parts)
ff=np.array([np.prod([q-i for i in range(p.max()+1)]) for p in parts],float)
subs=[S for r in range(2,k+1) for S in itertools.combinations(range(k),r)]
A=np.array([[len(set(p[list(S)])) for S in subs] for p in parts])
free=(q-A).astype(float)
with np.errstate(divide='ignore'): L=np.log(free/q)
L[L==-np.inf]=-1e6
sizes=np.array([len(S) for S in subs])
tests=[];names=[]
for T in [(i,) for i in range(k)]+subs:
    t=np.array([len(set(p[list(T)])) for p in parts])
    for i in range(k):
        if i in T or len(T)>=k: continue
        inn=np.array([p[i] in p[list(T)] for p in parts])
        for m in (1,2,6):
            w=(q-t).astype(float)**m-np.maximum(q-t-1,0).astype(float)**m; w/=w.max()
            tests.append(w*(inn-t/q)); names.append((i,T,m))
tests=np.array(tests)
t0=time.time(); N=0; worst=1
while time.time()-t0<secs:
    B=200; p=rng.random((B,1))**2; sc=rng.choice([1,2,5,15],(B,1))
    bias=np.exp(-rng.random((B,1))*2*(sizes-2)*rng.integers(0,2,(B,1)))
    m=np.where(rng.random((B,len(subs)))<p*bias, 1+rng.geometric(1/sc,(B,len(subs)))-1,0).astype(float)
    lw=np.log(ff)[:,None]+L@m.T; mx=lw.max(0); good=mx>-1e5
    W=np.exp(lw-mx)[:,good]; W/=W.sum(0); m=m[good]
    v=tests@W; N+=W.shape[1]
    a,b=np.unravel_index(v.argmin(),v.shape)
    if v[a,b]<worst:
        worst=v[a,b]
        print(N,worst,names[a],[(subs[j],int(c)) for j,c in enumerate(m[b]) if c],flush=True)
print("final",k,q,N,worst)
