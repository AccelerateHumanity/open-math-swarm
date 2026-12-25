# Independent recheck of the 40-point representation and of the computed side claims.
import numpy as np, random
from itertools import product
p=41
def col(d):
    d%=p
    if d==0: return 0
    return {1:1,32:2,40:3,9:4}[pow(d,10,p)]
classes={c:[d for d in range(p) if col(d)==c] for c in range(5)}
print(classes)
assert all(col(d)==col(-d) for d in range(p))
def cyc(a,b,c):
    if a==0: return b==c
    if b==0: return a==c
    if c==0: return a==b
    return not(a==b==c)
# witness counts N(d;a,b) for every difference
for r in range(1,5):
    tabs={tuple(tuple(sum(col(z)==a and col(d-z)==b for z in range(p)) for b in range(1,5)) for a in range(1,5)) for d in classes[r]}
    print('edge colour',r,'tables',tabs)
# col_two at all d including 0
print('min witnesses over all required, d incl 0:',min(sum(col(z)==a and col(d-z)==b for z in range(p)) for d in range(p) for a in range(1,5) for b in range(1,5) if cyc(a,b,col(d))))
pts=list(range(1,p)); M=np.array([[col(x-y) for y in pts] for x in pts]); I=np.eye(40,dtype=bool)
A=[M==c for c in range(5)]
assert (A[0]==I).all() and all(a.any() for a in A)
# full algebra: all 32x32 pairs of elements, relational composition vs relProd
subs=[[a for a in range(5) if s>>a&1] for s in range(32)]
h=[np.isin(M,s) for s in subs]
assert len({x.tobytes() for x in h})==32
for S,T in product(range(32),repeat=2):
    P=[c for c in range(5) if any(cyc(a,b,c) for a in subs[S] for b in subs[T])]
    assert (((h[S].astype(int)@h[T].astype(int))>0)==np.isin(M,P)).all()
print('all 1024 products, injectivity, identity OK; 40 = 2^3*5')
def comer(p,m):
    for g in range(2,p):
        x=1;L={}
        for i in range(p-1):
            if x in L: break
            L[x]=i%m; x=x*g%p
        if len(L)==p-1: break
    C=np.full(p,-1); 
    for k,v in L.items(): C[k]=v
    i=np.arange(p); return C, C[(i[:,None]-i[None,:])%p]
for p_,m in [(13,3),(41,4),(71,5),(101,5),(157,6),(277,6),(491,7)]:
    C,_=comer(p_,m); assert (p_-1)//m%2==0
    T=np.zeros((m,m),int)
    for z in range(2,p_): T[C[z],C[(1-z)%p_]]+=1
    mono=T[0,0]; T[0,0]=10**9
    print(p_,m,'mono',mono,'min',T.min())
# repeated deletion, random greedy
def shrink(p_,m,target,tries):
    _,M0=comer(p_,m); best=p_
    for t in range(tries):
        rnd=random.Random(t); alive=set(range(p_))
        W=np.stack([((M0==a).astype(np.int32)@(M0==b).astype(np.int32)) for a in range(m) for b in range(m)])
        ok=np.stack([(M0!=-1)&~((M0==a)&(a==b)) for a in range(m) for b in range(m)])
        order=list(range(p_)); rnd.shuffle(order)
        for v in order:
            c=M0[v]; D=np.zeros_like(W)
            for a in range(m):
                for b in range(m): D[a*m+b]=np.outer(c==a,c==b)
            ok2=ok.copy(); ok2[:,v,:]=False; ok2[:,:,v]=False
            if ((W-D)[ok2]>=1).all(): W=W-D; ok=ok2; alive.discard(v)
        best=min(best,len(alive))
        if best<=target: break
    return best
print('5 colours from 101 down to',shrink(101,5,93,40))
print('6 colours from 277 down to',shrink(277,6,205,6))
