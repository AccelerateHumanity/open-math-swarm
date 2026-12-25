# 10-point planar configurations with min degree>=3 and sum(k-2)>=12, rigid and irrational, by annealing in closed pools
import numpy as np, itertools as I, sys, pickle, random, time
import zlib
def zlib_h(x): return zlib.crc32(repr(x).encode())
def norm(p):
    p=p/np.abs(p).max(); 
    k=[x for x in p if abs(x)>1e-7][0]
    return p*np.sign(k)
def closure(P,lim):
    P=[norm(np.array(p,float)) for p in P]
    L={}
    for a,b in I.combinations(P,2):
        l=norm(np.cross(a,b));L[tuple(np.round(l,6)+0.)]=l
    out={tuple(np.round(p,6)+0.):(0,p) for p in P}
    for a,b in I.combinations(list(L.values()),2):
        x=np.cross(a,b)
        if np.abs(x).max()<1e-9: continue
        x=norm(x);k=tuple(np.round(x,6)+0.);c,_=out.get(k,(0,x));out[k]=(c+1,x)
    base=[k for k in out if any(np.allclose(out[k][1],p,atol=1e-6) for p in P)]
    r=sorted((k for k in out if k not in base),key=lambda k:-out[k][0])
    return [out[k][1] for k in base+r[:lim-len(base)]]
def lines_of(Q):
    n=len(Q);S=set()
    for i,j in I.combinations(range(n),2):
        l=np.cross(Q[i],Q[j]);l/=np.linalg.norm(l)
        f=frozenset(m for m in range(n) if abs(l@Q[m])<1e-7)
        if len(f)>=3:S.add(f)
    return S
def rigid(Q,L):
    n=len(Q);rows=[]
    for l in L:
        l=sorted(l);a,b=l[0],l[1]
        for c in l[2:]:
            r=np.zeros(3*n);r[3*a:3*a+3]=np.cross(Q[b],Q[c]);r[3*b:3*b+3]=np.cross(Q[c],Q[a]);r[3*c:3*c+3]=np.cross(Q[a],Q[b]);rows.append(r)
    s=np.linalg.svd(np.array(rows),compute_uv=False);rk=(s>1e-8).sum()
    return 3*n-rk-(8+n)
def ratl(x):
    from fractions import Fraction
    return abs(Fraction(x).limit_denominator(60)-Fraction(x))<1e-7
def irr(Q,L):
    # cross ratio coordinates in a frame
    n=len(Q)
    for f in I.combinations(range(n),4):
        M=np.array([Q[i] for i in f])
        if min(abs(np.linalg.det(np.delete(M,k,0))) for k in range(4))>1e-6:
            c=np.linalg.solve(M[:3].T,M[3]);T=np.linalg.inv(M[:3].T)/c[:,None]
            Y=(T@np.array(Q).T).T
            return any(not ratl(y[a]/y[b]) for y in Y for a in range(3) for b in range(3) if abs(y[b])>1e-7)
def inv(L,n):
    import hashlib
    col=[0]*n
    for _ in range(5):
        lc=[tuple(sorted(col[i] for i in l)) for l in L]
        new=[zlib_h((col[i],tuple(sorted(lc[k] for k,l in enumerate(L) if i in l)))) for i in range(n)];col=new
    return tuple(sorted(col))
def anneal(pool,trip,n,T,rng):
    N=len(pool);s=rng.sample(range(N),n);S=set(s)
    pass
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]));Tm=float(sys.argv[2]);n=int(sys.argv[3]);found={}
    phi=(1+5**.5)/2;t0=time.time()
    svals=[phi-1,2**.5,2**.5-1,3**.5,(3**.5-1)/2,(13**.5-1)/2,(17**.5-1)/4,-phi,phi*phi,1+2**.5,2+3**.5,(21**.5-3)/2,(1+13**.5)/6]
    while time.time()-t0<Tm:
        s=rng.choice(svals[:1]*5+svals)
        base=[(1,0,0),(0,1,0),(0,0,1),(1,1,1),rng.choice([(s,1,1),(s,1,0)])]
        P=closure(base,40)
        extra=rng.sample(P[5:],min(3,len(P)-5));P=closure(base+extra,rng.choice([40,70,110]))
        P=np.array(P);N=len(P);P/=np.linalg.norm(P,axis=1)[:,None]
        # line membership matrix
        S={}
        for i,j in I.combinations(range(N),2):
            l=np.cross(P[i],P[j]);l/=np.linalg.norm(l);m=np.abs(P@l)<1e-7
            if m.sum()>=3:S[m.tobytes()]=m
        M=np.array(list(S.values())).astype(int)
        for rep in range(6):
            cur=np.zeros(N,int);cur[rng.sample(range(N),n)]=1;cnt=M@cur;E=np.maximum(cnt-2,0).sum();T=1.2
            for it in range(2500):
                i=rng.choice(np.flatnonzero(cur));j=rng.randrange(N)
                if cur[j]: continue
                c2=cnt-M[:,i]+M[:,j];E2=np.maximum(c2-2,0).sum()
                if E2>=E or rng.random()<np.exp((E2-E)/T): cur[i]=0;cur[j]=1;cnt=c2;E=E2
                T=max(.25,T*.998)
                if E>=2*n-8:
                    Q=P[np.flatnonzero(cur)];L=lines_of(Q)
                    if min(sum(i in l for l in L) for i in range(n))<3: continue
                    k=inv(sorted(map(sorted,L)),n)
                    if k in found: continue
                    ok=rigid(Q,L)==0 and irr(Q,L);found[k]=(ok,s,Q,sorted(map(sorted,L)))
                    if ok: print("core",round(s,4),E,[''.join('0123456789ab'[i] for i in l) for l in found[k][3]],flush=True)
    pickle.dump(found,open("cores_%d_%s.pkl"%(n,sys.argv[1]),"wb"));print(len(found),sum(v[0] for v in found.values()))
