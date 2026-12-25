import random,sys,itertools,time
from functools import lru_cache
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
sys.setrecursionlimit(10000)
@lru_cache(None)
def prod(l,m):
    # LR: add horizontal strips of m_i with lattice condition
    if sum(l)<sum(m): return prod(m,l)
    N=len(l)+len(m); m=tuple(x for x in m if x)
    res=defaultdict(int)
    # rows: a[i][j]= number of i's in row j ; word reading right-to-left top-to-bottom lattice
    def rec(i,shape,prev):
        if i==len(m):
            res[tuple(shape)]+=1; return
        # prev[j]=number of (i-1) in row j
        def rows(j,left,cur,new):
            if j==N:
                if left==0: rec(i+1,new,cur)
                return
            cap=left if j==0 else min(left,shape[j-1]-shape[j])
            for t in range(cap+1):
                # lattice: # i in rows <=j  <= # (i-1) in rows <j
                if i>0 and sum(cur)+t>sum(prev[:j]): break
                rows(j+1,left-t,cur+[t],new+[shape[j]+t])
        rows(0,m[i],[],[])
    rec(0,list(l)+[0]*(N-len(l)),None)
    return dict(res)
def mul(A,B):
    r=defaultdict(int)
    for l,x in A.items():
        for m,y in B.items():
            if x and y:
                for n,c in prod(l,m).items(): r[n]+=c*x*y
    return r
def up(l,m): return tuple((a+b+1)//2 for a,b in zip(l,m))
def dn(l,m): return tuple((a+b)//2 for a,b in zip(l,m))
def parts(ell,M):
    return [p for p in itertools.product(range(M,-1,-1),repeat=ell) if all(p[i]>=p[i+1] for i in range(ell-1))]
def KL(ell,M,T,seed):
    R=random.Random(seed);P=parts(ell,M);t0=time.time();n=0
    while time.time()-t0<T:
        n+=1
        ka=R.randint(1,4);kb=R.randint(1,4)
        w=lambda: R.choice([1,1,1,2,3,5,10,Q(1,2),Q(1,10)])
        a={R.choice(P):w() for _ in range(ka)}; b={R.choice(P):w() for _ in range(kb)}
        if R.random()<.5: a={k:1 for k in a}; b={k:1 for k in b}
        cons=[(up(l,m),dn(l,m),a[l]*b[m]) for l in a for m in b]
        # choose d then minimal c, then minimal d
        mode=R.random()
        D={y:(1 if mode<.4 else w()) for _,y,_ in cons}
        C=defaultdict(int)
        for x,y,v in cons: C[x]=max(C[x],Q(v)/D[y])
        D2=defaultdict(int)
        for x,y,v in cons: D2[y]=max(D2[y],v/C[x])
        L=mul(a,b);G=mul(C,D2)
        for k,v in L.items():
            if G.get(k,0)<v:
                print("KL VIOLATION",ell,a,b,dict(C),dict(D2),k,v,G.get(k,0),flush=True);return
    print("KL ok",ell,M,n,flush=True)
def SLC(ell,M,T,seed):
    R=random.Random(seed);t0=time.time();n=0
    P=parts(ell,M)
    while time.time()-t0<T:
        n+=1
        z=[R.choice([0,1,1,Q(1,3),2,5,Q(1,10)]) for _ in range(ell)]
        mu=[R.choice([0,0,0,1,2,3]) for _ in range(ell)]; i=R.randrange(ell)
        def S(e):
            m=mu[:];m[i]+=e;r={}
            for l in P:
                if all(a>=b for a,b in zip(l,m)):
                    c=Q(1)
                    for a,b,x in zip(l,m,z): c*=Q(x)**(a-b)/factorial(a-b)
                    if c:r[l]=c
            return r
        A=S(2);B=S(0);C=S(1)
        L=mul(A,B);G=mul(C,C)
        for k,v in L.items():
            # valid only if nu within truncation: nu_1<=M
            if k[0]<=M and G.get(k,0)<v:
                print("SLC VIOLATION",ell,mu,i,z,k,v,G.get(k,0),flush=True);return
    print("SLC ok",ell,M,n,flush=True)
if __name__=="__main__":
    assert prod((2,1),(2,1))[(3,2,1,0)]==2
    T=float(sys.argv[1])
    for ell,M in [(1,8),(2,4),(2,7),(3,3),(3,4)]: KL(ell,M,T,int(sys.argv[2]))
    for ell,M in [(1,8),(2,5),(3,4)]: SLC(ell,M,T,int(sys.argv[2]))
