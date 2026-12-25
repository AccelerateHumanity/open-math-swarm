# Exact check, all monomials in alpha: s_l s_m expanded in factorial Schur basis by localization; LPP differences
# and Temperley-Lieb components F_{tau,D}. usage: exact_tl.py k n
import sys,itertools
from flint import fmpz_mpoly_ctx,Ordering
k,n=map(int,sys.argv[1:]); m=n-k
R=fmpz_mpoly_ctx.get(['a%d'%i for i in range(1,n)],Ordering.lex); g=R.gens(); O=g[0]*0; I1=O+1
y=[None,O]
for a in g: y.append(y[-1]+a)
parts=sorted([p for p in itertools.product(range(m,-1,-1),repeat=k) if all(p[i]>=p[i+1] for i in range(k-1))],key=sum)
def loc(lam,x):                       # tableau formula, entries added by columns-free recursion on the largest letter
    # branching: x_k strip; s_lam(x_1..x_k)=sum over horizontal strips prod (x_k - y_{k+j-i})
    memo={}
    def f(l,r):
        if r==0: return I1 if not any(l) else O
        if len(l)>r and any(l[r:]): return O
        if (l,r) in memo: return memo[l,r]
        t=O
        for q in itertools.product(*[range(l[i+1] if i+1<len(l) else 0,l[i]+1) for i in range(len(l))]):
            w=I1
            for i in range(len(l)):
                for j in range(q[i],l[i]):
                    ix=r+j-i
                    if ix<1: w=O;break
                    w=w*(x[r-1]-(y[ix] if ix<=n else O*0))
                    assert ix<=n
            if w!=0: t+=w*f(q,r-1)
        memo[l,r]=t; return t
    return f(tuple(lam),k)
pt={p:[y[p[i]+k-i] for i in range(k)] for p in parts}
leq=lambda a,b: all(u<=v for u,v in zip(a,b))
val={(p,q):(loc(p,pt[q]) if True else O) for p in parts for q in parts}
assert all(val[p,q]==0 for p in parts for q in parts if not leq(p,q))
def expand(a,b):
    c={}
    for v in parts:
        r=val[a,v]*val[b,v]
        for p in c:
            if leq(p,v): r-=c[p]*val[p,v]
        if r!=0:
            c[v]=r/val[v,v]            # exact division (raises otherwise)
    return c
C={}
for a,b in itertools.combinations_with_replacement(parts,2): C[a,b]=C[b,a]=expand(a,b)
sub=lambda A,B:{v:A.get(v,O)-B.get(v,O) for v in set(A)|set(B)}
neg=lambda A:sum(any(z<0 for z in p.coeffs()) for p in A.values())
bad=cnt=0
for a,b in itertools.combinations(parts,2):
    J=tuple(map(max,a,b));M=tuple(map(min,a,b)); cnt+=1; bad+=neg(sub(C[J,M],C[a,b]))
print('k',k,'n',n,'pairs',cnt,'negative',bad,flush=True)
setof=lambda p:frozenset(range(1,n+1))-{p[i]+k-i for i in range(k)}
inv={setof(p):p for p in parts}
def ncm(A):
    if not A: yield (); return
    for t in range(1,len(A),2):
        for u in ncm(A[1:t]):
            for v in ncm(A[t+1:]): yield ((A[0],A[t]),)+u+v
F={}; nz=badF=0
for r in range(0,min(m,k)+1):
  for A in itertools.combinations(range(1,n+1),2*r):
    rest=[i for i in range(1,n+1) if i not in A]
    ms=sorted(ncm(A),key=lambda t:sum(b-a for a,b in t),reverse=True)
    for D in itertools.combinations(rest,m-r):
      done=[]
      comp=lambda t,X:all((a in X)!=(b in X) for a,b in t)
      for t in ms:
        X=frozenset(D)|{a for a,b in t}; Y=frozenset(D)|{b for a,b in t}
        f=dict(C[inv[X],inv[Y]])
        for t2,f2 in done:
            if comp(t2,X): f=sub(f,f2)
        done.append((t,f)); nz+=sum(p!=0 for p in f.values()); badF+=neg(f)
      for U in itertools.combinations(A,r):       # consistency of every product with the TL expansion
        X=frozenset(D)|set(U);Y=frozenset(D)|(set(A)-set(U)); f=dict(C[inv[X],inv[Y]])
        for t2,f2 in done:
            if comp(t2,X): f=sub(f,f2)
        assert all(p==0 for p in f.values())
print('  TL components: nonzero coefficients',nz,'negative',badF)
