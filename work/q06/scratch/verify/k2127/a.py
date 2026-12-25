# independent check: finite facts F1-F4, and full constructive proof for q>=4
import itertools,random,sys
random.seed(7)
class GF:
    def __init__(s,p,k=1,mod=None):
        s.q=q=p**k
        dg=lambda a:[(a//p**i)%p for i in range(k)]
        en=lambda v:sum((x%p)*p**i for i,x in enumerate(v))
        def mu(a,b):
            r=0;A=dg(a);B=dg(b);acc=[0]*k
            for x in reversed(B): # Horner in generator
                top=acc[-1];acc=[0]+acc[:-1]
                acc=[(u-top*m)%p for u,m in zip(acc,mod)] if k>1 else [0]
                acc=[(u+x*v)%p for u,v in zip(acc,A)]
            return en(acc)
        s.A=[[en([x+y for x,y in zip(dg(a),dg(b))]) for b in range(q)] for a in range(q)]
        s.M=[[mu(a,b) if k>1 else a*b%p for b in range(q)] for a in range(q)]
        s.N=[s.A[a].index(0) for a in range(q)]
        s.I=[None]+[s.M[a].index(1) for a in range(1,q)]
        for a in range(1,q): assert sorted(s.M[a])==list(range(q))
    def sub(s,a,b): return s.A[a][s.N[b]]
    def mm(s,X,Y):
        R=[]
        for r in X:
            o=[0]*len(Y[0])
            for x,yr in zip(r,Y):
                if x: o=[s.A[u][s.M[x][v]] for u,v in zip(o,yr)]
            R.append(o)
        return R
    def rref(s,X):
        X=[r[:] for r in X];r=0;d=1;piv=[]
        for c in range(len(X[0]) if X else 0):
            p=next((i for i in range(r,len(X)) if X[i][c]),None)
            if p is None: continue
            if p!=r: X[p],X[r]=X[r],X[p];d=s.N[d]
            d=s.M[d][X[r][c]];iv=s.I[X[r][c]];X[r]=[s.M[iv][x] for x in X[r]]
            for i in range(len(X)):
                if i!=r and X[i][c]:
                    f=s.N[X[i][c]];X[i]=[s.A[u][s.M[f][v]] for u,v in zip(X[i],X[r])]
            piv.append(c);r+=1
        return X,r,d,piv
    def rank(s,X): return s.rref(X)[1]
    def det(s,X): x=s.rref(X); return x[2] if x[1]==len(X) else 0
    def inv(s,X):
        n=len(X);Y=s.rref([X[i]+[int(i==j) for j in range(n)] for i in range(n)])
        assert Y[3][:n]==list(range(n)); return [r[n:] for r in Y[0]]
    def shift(s,X,l): return [[s.sub(x,l) if i==j else x for j,x in enumerate(r)] for i,r in enumerate(X)]
    def free(s,X): return all(s.det(s.shift(X,l)) for l in range(s.q))
    def rnd(s,n): 
        while 1:
            X=[[random.randrange(s.q) for _ in range(n)] for _ in range(n)]
            if s.det(X): return X
    def pm(s,f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g): r[i+j]=s.A[r[i+j]][s.M[x][y]]
        return tuple(r)
def I(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def dsum(Bs):
    n=sum(map(len,Bs));R=[[0]*n for _ in range(n)];o=0
    for B in Bs:
        for i,r in enumerate(B): R[o+i][o:o+len(B)]=r
        o+=len(B)
    return R
def classes(K,n):
    mon={d:[t+(1,) for t in itertools.product(range(K.q),repeat=d)] for d in range(1,n+1)}
    red={d:set() for d in mon}
    for a in range(1,n):
        for b in range(a,n-a+1):
            for f in mon[a]:
                for g in mon[b]: red[a+b].add(K.pm(f,g))
    irr=[f for d in mon for f in mon[d] if f not in red[d] and f[0]]
    ed=[]
    for f in irr:
        g=f
        while len(g)-1<=n: ed.append(g); g=K.pm(g,f)
    def rec(i,rem):
        if rem==0: yield []; return
        for j in range(i,len(ed)):
            if len(ed[j])-1<=rem:
                for t in rec(j,rem-len(ed[j])+1): yield [ed[j]]+t
    for m in rec(0,n):
        yield m,dsum([[[ (K.N[f[i]] if j==len(f)-2 else int(i==j+1)) for j in range(len(f)-1)] for i in range(len(f)-1)] for f in m])
def fact(K,n,dB,sl=False,T=40000):
    pool=[];bad=[];c=0
    if n==2: pool=[X for X in ([[a,b],[c1,d]] for a,b,c1,d in itertools.product(range(K.q),repeat=4)) if K.det(X)==dB and K.free(X)]
    pool=[(X,K.inv(X)) for X in pool]
    for m,D in classes(K,n):
        if sl and K.det(D)!=1: continue
        c+=1;t=0;ok=False
        while t<T:
            if t>=len(pool):
                if n==2: break
                X=K.rnd(n)
                if K.det(X)!=dB or not K.free(X): continue
                pool.append((X,K.inv(X)))
            B,Bi=pool[t];t+=1
            C=K.mm(Bi,D)
            if K.free(C): assert K.mm(B,C)==D; ok=True;break
        if not ok: bad.append(m)
    print("fact q",K.q,"n",n,"detB",dB,"SL" if sl else "","classes",c,"fail",bad,flush=True)
F2,F3=GF(2),GF(3)
for n in(3,4,5): fact(F2,n,1)
fact(F3,3,1);fact(F3,3,2);fact(F3,2,1);fact(F3,2,2);fact(F3,4,1,True)
# lemma 1, exactly via the conic, for every (s,d), every t, some u; count failures
for K in [GF(2,2,[1,1]),GF(5),GF(7),GF(2,3,[1,1,0]),GF(3,2,[1,0]),GF(11),GF(13)]:
    q=K.q;A,M,N=K.A,K.M,K.N
    irr=lambda t,d: all(A[A[M[x][x]][N[M[t][x]]]][d] for x in range(q))
    T=[t for t in range(q) if irr(t,1)]
    assert len(T)==(q//2 if q%2==0 else (q-1)//2)>=2
    f=0
    for s in range(q):
      for d in range(1,q):
        rep=[x for x in range(q) if A[A[M[x][x]][N[M[s][x]]]][d]==0]
        ddisc = s==0 if q%2==0 else M[s][s]==M[4%K.q if K.q in(5,7,11,13) else 1][d]
        for t in T:
          for u in range(q):
            if not irr(u,d): continue
            if ddisc and u==M[t][rep[0]]: continue
            sol=False
            for a in range(q):
              for c in range(q):
                b=K.sub(A[M[c][d]][M[a][s]],u)
                if K.sub(M[a][K.sub(t,a)],M[b][c])==1:
                    B=[[a,b],[c,K.sub(t,a)]];C=K.mm(K.inv(B),[[0,N[d]],[1,s]])
                    assert K.free(B) and K.free(C); sol=True;break
              if sol:break
            f+=not sol
    print("lemma1 q",q,"failures",f,flush=True)
# Lemma 3: random + structured matrices with rank(A-l)>=2 : directly search for u,v and do (b)
def vec(K,n): return [random.randrange(K.q) for _ in range(n)]
def ap(K,X,v): return [r[0] for r in K.mm(X,[[x] for x in v])]
def ext(K,rows,n,P=None): # extend by random vectors in span P (list) or whole
    rows=[r[:] for r in rows]
    tgt=len(P) if P else n
    while len(rows)<tgt:
        w=vec(K,n) if not P else K.mm([vec(K,len(P))],P)[0]
        if K.rank(rows+[w])==len(rows)+1: rows.append(w)
    return rows
def lem3(K,X):
    n=len(X)
    for _ in range(100000):
        u,v=vec(K,n),vec(K,n);au,av=ap(K,X,u),ap(K,X,v)
        if K.rank([u,v,au,av])==4: break
    else: return None
    mi=lambda a,b:[K.sub(x,y) for x,y in zip(a,b)]
    n1,n2=mi(au,u),mi(av,v)
    P=ext(K,[u,v,n1,n2],n)[:n-1]
    while 1:
        z=vec(K,n)
        if K.rank(P+[z])==n and K.rank(P+[ap(K,X,z)])==n: break
    S=[u,v,z]+P[2:]
    Q=[list(c) for c in zip(*S)]
    Y=K.mm(K.inv(Q),K.mm(X,Q))
    D=[r[:3] for r in Y[:3]]
    assert K.det(D) and K.rank(K.shift(D,1))<=1
    return Y
# Lemma 2 exhaustively over dets
def lem2(K,D):
    while 1:
        B=K.rnd(3)
        if K.det(B)==1 and K.free(B):
            C=K.mm(K.inv(B),D)
            if K.free(C): return B,C
for K in [GF(2,2,[1,1]),GF(5),GF(7),GF(3,2,[1,0])]:
    for d in range(1,K.q): lem2(K,[[1,0,0],[0,1,0],[0,0,d]])
    lem2(K,[[1,1,0],[0,1,0],[0,0,1]]); print("lemma2 ok q",K.q,flush=True)
for K,n in [(GF(2,2,[1,1]),5),(GF(5),5),(F2,5),(F3,5),(F2,6),(F3,6)]:
    c=0
    for m,X in classes(K,n):
        if min(K.rank(K.shift(X,l)) for l in range(K.q))>=2:
            assert lem3(K,X) is not None,m; c+=1
    print("lemma3 ok q",K.q,"n",n,"classes",c,flush=True)
