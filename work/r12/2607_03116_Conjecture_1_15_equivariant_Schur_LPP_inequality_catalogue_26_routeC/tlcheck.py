# Independent exact test (full polynomials in alpha) of Theorem 2/Theorem 1.  usage: tlcheck.py k n
# basis b=(symbols, partner) of L(2 omega_k) ; c_nu[b] = coefficient of s_nu in F_b, by the recursion
#   c_{nu+box}[b] = ( s_i(c_nu)[exp(alpha_i E_i) b] - c_nu[b] )/alpha_i ,  c_0[b] = delta(b = highest)
import sys,itertools,random
from collections import defaultdict
from math import comb
k,n=int(sys.argv[1]),int(sys.argv[2]); m=n-k
def ncm(A):
    if not A: yield (); return
    for t in range(1,len(A),2):
        for u in ncm(A[1:t]):
            for v in ncm(A[t+1:]): yield ((A[0],A[t]),)+u+v
def mk(D,arcs): return (tuple(sorted(D)),tuple(sorted(arcs)))
def compat(J,K):
    J,K=set(J),set(K); A=sorted(J^K)
    return [mk(J&K,t) for t in ncm(A) if all((a in J)!=(b in J) for a,b in t)]
basis=[mk(D,t) for d in range(k+1) for D in itertools.combinations(range(1,n+1),d)
       for A in itertools.combinations([x for x in range(1,n+1) if x not in D],2*(k-d)) for t in ncm(A)]
def noncross(t): return not any(a<c<b<d for a,b in t for c,d in t)
def E(i,b):            # raising operator: i+1 -> i
    D,t=set(b[0]),b[1]; P={}
    for a,c in t: P[a]=c;P[c]=a
    sy=lambda x:2 if x in D else 1 if x in P else 0
    s=(sy(i),sy(i+1)); r=defaultdict(int)
    if s==(0,2):
        D2=D-{i+1}; r[mk(D2,t+((i,i+1),))]+=2
        for a,c in t:
            R=tuple(z for z in t if z!=(a,c))
            for q in (((a,i),(i+1,c)),((a,i+1),(i,c))):
                w=R+tuple(tuple(sorted(z)) for z in q)
                if noncross(w): r[mk(D2,w)]+=1
    elif s==(1,1) and P[i]==i+1: r[mk(D|{i},tuple(z for z in t if z!=(i,i+1)))]+=1
    elif s==(0,1):
        c=P[i+1]; r[mk(D,tuple(z for z in t if i+1 not in z)+(tuple(sorted((i,c))),))]+=1
    elif s==(1,2):
        c=P[i]; r[mk((D-{i+1})|{i},tuple(z for z in t if i not in z)+(tuple(sorted((i+1,c))),))]+=1
    return r
Et={i:{b:E(i,b) for b in basis} for i in range(1,n)}
subs=list(itertools.combinations(range(1,n+1),k))
# Phi intertwines E
for J in subs:
  for K in subs:
    for i in range(1,n):
      L=defaultdict(int);R=defaultdict(int)
      for b in compat(J,K):
        for c,v in Et[i][b].items(): L[c]+=v
      for X,Y in((J,K),(K,J)):
        if i+1 in X and i not in X:
          X2=tuple(sorted(set(X)-{i+1}|{i}))
          for b in (compat(X2,Y) if X is J else compat(Y,X2)): R[b]+=1
      if dict(L)!=dict(R): sys.exit(('Phi fails',J,K,i))
E2={i:{} for i in Et}
for i in Et:
  for b in basis:
    r=defaultdict(int)
    for c,v in Et[i][b].items():
      for d,u in Et[i][c].items(): r[d]+=u*v
    assert all(v%2==0 and v>=0 for v in r.values()); E2[i][b]={d:v//2 for d,v in r.items()}
def sact(i,p):         # alpha_i->-alpha_i, alpha_{i+-1}->alpha_{i+-1}+alpha_i ; exponent tuple index i-1
    r=defaultdict(int)
    for e,v in p.items():
        l=e[i-2] if i>=2 else 0; h=e[i] if i<n-1 else 0
        for a in range(l+1):
            for b in range(h+1):
                f=list(e); f[i-1]+=a+b
                if i>=2:f[i-2]-=a
                if i<n-1:f[i]-=b
                r[tuple(f)]+=(-1)**e[i-1]*comb(l,a)*comb(h,b)*v
    return r
high=mk(range(1,k+1),()); c={tuple(range(1,k+1)):{high:{(0,)*(n-1):1}}}
for J in sorted(subs,key=sum):
    if J in c: continue
    i=next(x-1 for x in J if x>1 and x-1 not in J)
    cv=c[tuple(sorted(set(J)-{i+1}|{i}))]; sc={b:sact(i,p) for b,p in cv.items()}; out={}
    for b in basis:
        r=defaultdict(int)
        for e,v in sc.get(b,{}).items(): r[e]+=v
        for e,v in cv.get(b,{}).items(): r[e]-=v
        for d,u in Et[i][b].items():
            for e,v in sc.get(d,{}).items(): f=list(e);f[i-1]+=1;r[tuple(f)]+=u*v
        for d,u in E2[i][b].items():
            for e,v in sc.get(d,{}).items(): f=list(e);f[i-1]+=2;r[tuple(f)]+=u*v
        q={}
        for e,v in r.items():
            if v: assert e[i-1]>0; f=list(e);f[i-1]-=1;q[tuple(f)]=v
        if q: out[b]=q
    c[J]=out
neg=sum(v<0 for x in c.values() for p in x.values() for v in p.values()); tot=sum(len(p) for x in c.values() for p in x.values())
# check against the tableau definition at all fixed points x=y_I (random y)
random.seed(5); y=[0]+[random.randint(-99,99) for _ in range(2*n)]; al=[y[i+1]-y[i] for i in range(1,n)]
def ev(p):
    s=0
    for e,v in p.items():
        for a,z in zip(al,e): v*=a**z
        s+=v
    return s
def schur(J,x):
    lam=[J[k-1-i]-(k-i) for i in range(k)]; cells=[(i,j) for i in range(k) for j in range(lam[i])]
    def rec(t,T):
        if t==len(cells): return 1
        i,j=cells[t];s=0
        for v in range(max(T.get((i,j-1),1),T.get((i-1,j),0)+1),k+1):
            T[i,j]=v; z=x[v-1]-y[v+j-i]
            if z: s+=z*rec(t+1,T)
            del T[i,j]
        return s
    return rec(0,{})
val={(J,I):schur(J,[y[a] for a in I]) for J in subs for I in subs}
Fv=defaultdict(int)
for J in subs:
    for b,p in c[J].items():
        z=ev(p)
        for I in subs: Fv[b,I]+=z*val[J,I]
bad=0;ch=0
for J in subs:
  for K in subs:
    C=compat(J,K)
    jn=tuple(map(max,J,K));mt=tuple(map(min,J,K)); assert set(C)<=set(compat(jn,mt))
    for I in subs: ch+=1; bad+= val[J,I]*val[K,I]!=sum(Fv[b,I] for b in C)
print('k',k,'n',n,'basis',len(basis),'alpha-monomials',tot,'negative',neg,'| product identities',ch,'bad',bad,flush=True)
