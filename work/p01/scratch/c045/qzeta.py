# 2605.26916 Conj 4.9 (q-zeta at [-1]_q): test on preorder posets, then on general discrete polymatroids P_G (Minkowski sums of simplices with 0)
import itertools,random,sys
import sympy as sp
q,t=sp.symbols('q t')
def Zq_at(P,rank):
    els=sorted(P); idx={p:i for i,p in enumerate(els)}; n=len(els)
    le=[[all(a<=b for a,b in zip(x,y)) for y in els] for x in els]
    d=max(rank(p) for p in els)-min(rank(p) for p in els)
    vals=[]
    vec=[q**rank(p) for p in els]  # chains of length 1 ending at p
    ms=[];
    cur=vec
    for m in range(2,d+3):
        ms.append(m); vals.append(sp.expand(sum(cur)))
        cur=[sp.expand(sum(cur[i] for i in range(n) if le[i][j])*q**rank(els[j])) for j in range(n)]
    xs=[(q**m-1)/(q-1) for m in ms]; X=-1/q
    res=0
    for i in range(len(xs)):
        term=vals[i]
        for j in range(len(xs)):
            if j!=i: term=term*(X-xs[j])/(xs[i]-xs[j])
        res+=term
    return sp.factor(sp.cancel(res)),d
def rhs(P,rank,sign):
    S=set(P); res=0
    for a in P:
        if any(tuple(a[k]+(1 if k==i else 0) for k in range(len(a))) in S for i in range(len(a))): continue
        cov=sum(1 for i in range(len(a)) if a[i]>0 and tuple(a[k]-(1 if k==i else 0) for k in range(len(a))) in S)
        res+=q**(-cov)
    return sp.factor(sign*res)
def polymatroid(n,sets):  # lattice points of sum of Delta^0_I
    P={tuple([0]*n)}
    for I in sets:
        P={tuple(p[k]+(1 if k==i else 0) for k in range(n)) for p in P for i in list(I)+[None]} if True else P
    return P
def preorders(n):
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for bits in range(1<<len(pairs)):
        r=[1<<i for i in range(n)]
        for k,(i,j) in enumerate(pairs):
            if bits>>k&1: r[j]|=1<<i
        if all((r[i]|r[j])==r[j] for i in range(n) for j in range(n) if r[j]>>i&1): yield r
rank=lambda p:sum(p)
bad=0;cnt=0
seen=set()
for n in (2,3):
    for r in preorders(n):
        # Q_tau = sum over e of Delta^0_{U(e)} where U(e)=principal filter
        U=[[j for j in range(n) if r[j]>>e&1] for e in range(n)]
        P=polymatroid(n,U); key=frozenset(P)
        if key in seen: continue
        seen.add(key)
        L,d=Zq_at(P,rank); R=rhs(P,rank,(-1)**n); cnt+=1
        if sp.simplify(L-R)!=0: bad+=1; print("preorder fail",r,L,R)
print("preorders tested",cnt,"bad",bad,flush=True)
random.seed(1); bad=0
for trial in range(int(sys.argv[1])):
    n=random.choice([2,3,3]); m=random.randint(1,4)
    sets=[tuple(sorted(random.sample(range(n),random.randint(1,n)))) for _ in range(m)]
    P=polymatroid(n,sets); L,d=Zq_at(P,rank); R=rhs(P,rank,(-1)**d)
    ok=sp.simplify(L-R)==0
    if not ok:
        bad+=1
        if bad<=5: print("general fail",n,sets,"d",d,L,R,flush=True)
print("general polymatroids bad",bad)
