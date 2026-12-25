# independent check: subgroup lattices of C_{p^2}xC_p and M_{p^3}, plus exact EF game on actual lattices
import itertools, sys
from functools import lru_cache
def build(p,nonab):
    q=p*p; E=[(i,j) for i in range(q) for j in range(p)]
    # element x^i y^j ; y^-1 x y = x^(1+p) => y^j x^k = x^(k (1+p)^(-j)) y^j
    inv=[pow(1+p,-j,q) if nonab else 1 for j in range(p)]
    mul=lambda a,b:((a[0]+b[0]*inv[a[1]])%q,(a[1]+b[1])%p)
    if p==3: assert all(mul(mul(a,b),c)==mul(a,mul(b,c)) for a in E for b in E for c in E)
    e=(0,0)
    def cyc(g):
        s=[e];x=g
        while x!=e: s.append(x);x=mul(x,g)
        return frozenset(s)
    def gen(S):
        S=set(S)|{e};fr=list(S);gs=list(S)
        while fr:
            n=[]
            for a in fr:
                for g in gs:
                    b=mul(a,g)
                    if b not in S:S.add(b);n.append(b)
            fr=n
        return frozenset(S)
    subs={cyc(g) for g in E}; C=list(subs)
    # both groups are 2-generated and of order p^3; close under join with cyclics to fixpoint
    todo=list(subs)
    while todo:
        H=todo.pop()
        for c in C:
            if c<=H: continue
            J=gen(H|c)
            if J not in subs: subs.add(J);todo.append(J)
    L=sorted(subs,key=lambda s:(len(s),sorted(s)))
    iv={a:next(b for b in E if mul(a,b)==e) for a in E}
    nor=[all(mul(mul(iv[g],h),g) in H for g in [(1,0),(0,1)] for h in H) for H in L]
    le=[[a<=b for b in L] for a in L]
    return L,le,nor
def typ(le):
    n=len(le); d=[(sum(r[i] for r in le),sum(le[i])) for i in range(n)]
    return d
D={}
for p in (3,5,7,11):
    for t in (0,1):
        L,le,nor=build(p,t);D[p,t]=(L,le,nor);n=len(L);d=typ(le)
        assert n==2*p+4
        aset=[i for i in range(n) if d[i]==(2,3)]   # below: 0,self ; above: self,Omega,1
        nonn=[i for i in range(n) if not nor[i]]
        assert len(aset)==p and nonn==(aset if t else []), (p,t,aset,nonn)
        # swapping any two same-type elements is an automorphism (order depends only on type)
        ok=all(le[i][j]==(i==j) if d[i]==d[j] else len({le[x][y] for x in range(n) for y in range(n) if d[x]==d[i] and d[y]==d[j]})==1 for i in range(n) for j in range(n))
        print(p,'M' if t else 'A',n,'nonnormal',len(nonn),'degree types',sorted(set((x,d.count(x)) for x in d)),'type-determined',ok); assert ok
def EF(X,x,Y,y,k):
    A,B=D[X][1],D[Y][1]
    def ok(ps,a,b): return all((A[a][u],A[u][a],a==u)==(B[b][v],B[v][b],b==v) for u,v in ps)
    @lru_cache(None)
    def win(ps,k):
        if k==0:return True
        P=sorted(ps)
        return all(any(ok(P,a,b) and win(ps|{(a,b)},k-1) for b in range(len(B))) for a in range(len(A))) and \
               all(any(ok(P,a,b) and win(ps|{(a,b)},k-1) for a in range(len(A))) for b in range(len(B)))
    return ok([],x,y) and win(frozenset({(x,y)}),k)
def aof(X):
    d=typ(D[X][1]);return d.index((2,3))
for X,Y,k in (((3,0),(5,1),2),((5,0),(7,1),2),((5,0),(7,1),3),((5,1),(7,0),3)):
    print('EF',X,Y,'k',k,'(L,a):',EF(X,aof(X),Y,aof(Y),k),'(L,0):',EF(X,0,Y,0,k),flush=True)
print('same lattice A_p vs M_p at p=5 (rank 3, a vs a):',EF((5,0),aof((5,0)),(5,1),aof((5,1)),3))
