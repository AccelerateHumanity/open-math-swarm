"""Reviewer's independent recheck of the PROOF steps (own code).
A: exact exponent of [t_i,t_j] in Z[S_n], all i<j, n<=8 (int64 with a size bound assert).
B: Lemma 1, Lemma 2 (functional identities) on random integer words, general i,j,r,s.
C: F_0([t_i,t_j]^r) = q!/(q-2r)! F_r(1), literally in Z[S_n], n<=7, every r <= min(j-i, q//2).
D: the group-algebra identities of the upper bound at q=1, n<=6."""
import itertools, random
from math import prod
import numpy as np
random.seed(1)

class Alg:
    def __init__(s, n):
        s.n=n; s.P=list(itertools.permutations(range(n))); s.ix={p:a for a,p in enumerate(s.P)}
        s.one=np.zeros(len(s.P),dtype=np.int64); s.one[s.ix[tuple(range(n))]]=1
        s.c={}
    def cyc(s,l,k):
        p=list(range(s.n))
        for x in range(l,k): p[x]=x+1
        p[k]=l; return tuple(p)
    def perm_right(s,g):                 # index table sigma -> sigma g, (sigma g)(x)=sigma(g(x))
        if g not in s.c:
            s.c[g]=np.array([s.ix[tuple(p[g[x]] for x in range(s.n))] for p in s.P])
        return s.c[g]
    def rt(s,x,l):                       # x * t_l, l 0-based
        assert np.abs(x).max()<2**55
        y=np.zeros_like(x)
        for k in range(l,s.n): y[s.perm_right(s.cyc(l,k))]+=x
        return y
    def br(s,x,i,j): return s.rt(s.rt(x,i),j)-s.rt(s.rt(x,j),i)

for n in range(2,9):
    A=Alg(n)
    for i in range(n):
        for j in range(i+1,n):
            x=A.one; m=0; q=n-j
            while x.any():
                if n<=7 and m>=1 and m<=min(j-i,q//2):
                    w=[random.randint(-5,5) for _ in range(n)]
                    val=sum(int(x[a])*prod(w[p[l]] for l in range(j-m,j)) for a,p in enumerate(A.P) if x[a])
                    assert val==prod(q-u for u in range(2*m))*prod(w[j+2*u]-w[j+2*u+1] for u in range(m))
                x=A.br(x,i,j); m+=1
            assert m==min(j-i+1,(n-j-1+1)//2+1),(n,i,j,m)   # ceil((n-(j+1))/2)=(n-j)//2
    print("A,C ok n =",n,flush=True)

def mv(l,k,v): v=list(v); x=v.pop(l); v.insert(k,x); return v
def P(o,s,v): return prod(v[o+2*m]-v[o+2*m+1] for m in range(s))
cnt=0
for _ in range(6000):
    n=random.randint(2,12); i=random.randrange(n-1); j=random.randint(i+1,n-1)
    R=min(j-i,(n-j)//2)
    v=[random.randint(-9,9) for _ in range(n)]
    s=random.randint(0,(n-j)//2); l=random.randint(0,j)
    if j+2*s<=n:
        k=n-j-2*s
        assert sum(P(j,s,mv(l,k2,v)) for k2 in range(j,n))==(k*P(j+1,s,v) if k else 0)
    if R:
        r=random.randint(1,R); s=random.randrange(r); q=n-j
        F=lambda s:(lambda u:prod(u[j-r+s:j])*P(j,s,u))
        f=F(s); Rm=lambda a,H:(lambda u:sum(H(mv(a,k,u)) for k in range(a,n)))
        assert Rm(i,Rm(j,f))(v)-Rm(j,Rm(i,f))(v)==(q-2*s)*(q-2*s-1)*F(s+1)(v); cnt+=1
print("B ok",cnt)

for n in range(2,7):
    A=Alg(n); d=len(A.P); N=n-1
    tab=np.array([A.perm_right(g) for g in A.P])  # tab[g][sigma]=sigma g
    def mul(x,y):
        z=np.zeros(d,dtype=np.int64)
        for g in np.nonzero(y)[0]: z[tab[g]]+=x*y[g]
        return z
    e=A.one
    T=[None]*N
    for a in range(N):
        T[a]=np.zeros(d,dtype=np.int64); T[a][A.ix[A.cyc(a,a+1)]]=1
    t=[A.rt(e,l) for l in range(n)]
    M=lambda *a:__import__('functools').reduce(mul,a)
    B=lambda i,j:mul(t[i],t[j])-mul(t[j],t[i])
    eq=np.array_equal
    assert eq(t[N],e)
    for i in range(N):
        assert eq(t[i],e+mul(T[i],t[i+1])) and eq(M(T[i],t[i+1],t[i]),mul(t[i+1],t[i]))
        for j in range(i+2,n): assert eq(mul(T[i],t[j]),mul(t[j],T[i])) and eq(B(i,j),mul(T[i],B(i+1,j)))
    for J in range(N-1):
        assert eq(B(J,J+1),M(e-T[J+1],T[J],t[J+2],t[J+1]))
        b=B(J,J+1); assert eq(M(T[J],t[J+1],b),mul(t[J+1],b))
        assert not mul(b,t[J]).any() and not mul(b,b).any()
        assert not mul(e+T[J+1],b).any()
        assert eq(mul(T[J+1]+e,t[J]), mul(T[J+1]+e+M(T[J],T[J+1],t[J+2]),T[J]+e))
    for J in range(N-2):
        z=np.array([random.randint(-2,2) for _ in range(d)])
        for w in (mul(t[J+1],z) if n<6 else t[J+1],B(J+1,J+2)):
            assert eq(M(T[J],B(J+1,J+2),T[J],w),M(t[J+1],e-T[J+1],T[J],t[J+2],w))
        for u in range(J+3,N):
            S=T[u]+e
            assert eq(mul(S,t[J]),mul(S,T[J]+e)+M(T[J],T[J+1],S,t[J+2]))
            assert eq(mul(S,B(J,J+1)),M(M(T[J],T[J+1])-M(T[J+1],T[J]),S,t[J+2],t[J+1]))
    print("D ok n =",n,flush=True)
