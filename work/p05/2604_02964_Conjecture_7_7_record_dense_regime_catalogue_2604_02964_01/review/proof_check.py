"""Independent review check for the disproof of arXiv:2604.02964, Conjecture 7.7(a). Written without using verify.py.
A: B_n as Bruhat-style products over all subsets and all orders; Fibonacci count; disjoint three-family recursion; record facts.
B: pointwise FS(u,v) <= n+W_n and equality with max over i<=n+1; lemma summed inequality U_{n+1} <= phi^4 U_n - R_n + 5/2 N^2 exactly.
C: certificate: symbolic (sympy) for generic r and r=0.
D: exact E[FS]-n through an integer left-to-right dynamic programme on (reflected walk, last indicators, trailing-fixed state)."""
import itertools, sys
from fractions import Fraction as F
from collections import defaultdict
import sympy as sp

def mul(a,b): return tuple(a[b[i]-1] for i in range(len(b)))        # (ab)(i)=a(b(i))
def s(i,N): x=list(range(1,N+1)); x[i-1],x[i]=x[i],x[i-1]; return tuple(x)
def Bool(n,N):
    e=tuple(range(1,N+1)); out=set()
    for k in range(n):
        for l in itertools.permutations(range(1,n),k):
            w=e
            for i in l: w=mul(w,s(i,N))
            out.add(w)
    return out
def chi(w): return [int(any(w[k]>w[j] for k in range(j))) for j in range(len(w))]
def fs1(w): return max([1]+[i+1 for i in range(len(w)) if w[i]!=i+1])
def FS(u,v):
    a,b=chi(u),chi(v); return max(sum(a[i-1:])+sum(b[i-1:])+i-1 for i in range(1,2+max(fs1(u),fs1(v))))
def walk(u,v,k):
    a,b=chi(u),chi(v); r=0
    for j in range(k): r=max(0,r+a[j]+b[j]-1)
    return r
NM=7; fib=[0,1]
while len(fib)<40: fib.append(fib[-1]+fib[-2])
phi=(1+sp.sqrt(5))/2
def G(p,q,r):
    h=(1,phi); l=(sp.Integer(-1),sp.Rational(-3,4),sp.Rational(1,2)); c=(sp.Rational(1,4),sp.Rational(1,2),sp.Integer(2))
    return h[p]*h[q]*r*(r+1)/2+l[p+q]*r+c[p+q]
T={0:[(0,0),(0,1)],1:[(1,0),(1,1),(0,1)]}
B={n:Bool(n,NM+1) for n in range(1,NM+1)}
brute={}; stat={}
for n in range(1,NM+1):
    assert len(B[n])==fib[2*n-1]
    if n<NM:
        t=s(n,NM+1); f1=B[n]; f2={mul(t,c) for c in f1}; f3={mul(c,t) for c in f1 if c[n-1]!=n}
        assert f1|f2|f3==B[n+1] and len(f1)+len(f2)+len(f3)==len(B[n+1])
        for c in f1:
            x=chi(c); assert x[n-1]==int(c[n-1]!=n)
            assert x[n]==0
            y=chi(mul(t,c)); assert y[:n]==x[:n] and y[n]==1
            if c[n-1]!=n: z=chi(mul(c,t)); assert z[:n-1]==x[:n-1] and z[n-1:n+1]==[0,1]
    tot=0; cnt=defaultdict(int); R=0
    pairs=itertools.product(B[n],repeat=2) if n<=6 else None
    if pairs is None: continue
    for u,v in pairs:
        f=FS(u,v); w=walk(u,v,n); a,b=chi(u),chi(v)
        assert f<=n+w
        assert n+w==max(sum(a[i-1:n])+sum(b[i-1:n])+i-1 for i in range(1,n+2))
        tot+=f; R+=w; cnt[a[n-1],b[n-1],walk(u,v,n-1)]+=1
    brute[n]=F(tot,len(B[n])**2)-n
    U=sum(m*G(p,q,r) for (p,q,r),m in cnt.items()); stat[n]=(U,R,len(B[n]))
for n in range(1,6):
    U,R,N=stat[n]; d=sp.nsimplify(phi**4*U-R+sp.Rational(5,2)*N**2-stat[n+1][0]); assert sp.N(d,30)>0
print("A,B ok; brute E[FS]-n:",{n:(str(x),float(x)) for n,x in brute.items()})

r=sp.symbols('r')
print("C: slack = RHS-LHS")
for p in (0,1):
    for q in (0,1):
        def slack(rr,pos):
            st=(lambda e: e) if pos else (lambda e: max(0,e))
            return sp.expand(phi**4*G(p,q,rr)-st(rr+p+q-1)+sp.Rational(5,2)-sum(G(x2,y2,st(rr+x+y-1)) for x,x2 in T[p] for y,y2 in T[q]))
        P=sp.Poly(sp.simplify(slack(r,True)),r); c=[sp.radsimp(sp.simplify(x)) for x in P.all_coeffs()]
        assert P.degree()<=1; s0=sp.simplify(slack(sp.Integer(0),False)); s1=sp.simplify(P.eval(1)); sl=sp.simplify(P.coeff_monomial(r))
        assert s0>0 and s1>0 and sl>0; print((p,q),"r=0:",s0,float(s0)," r=1:",s1,float(s1)," slope:",sl,float(sl))
for p,q in ((0,0),(0,1),(1,1)): print("min over r>=0 of G",(p,q),[float(G(p,q,x)) for x in (0,.5,1)], "disc",float(sp.discriminant(G(p,q,r),r)))

# D: left to right. State (a=chi_n(u),b=chi_n(v),W_{n-1}); E[W_n] = E[max_{i<=n+1}Y_i]-n.
# FS = that max unless only i>m+1 attains it (m=max FS(u),FS(v)); then FS=max_{i<=m+1}=m+W_m(u,v), a pair in B_m not both in B_{m-1}.
import numpy as np
def series(nmax,want):
    K=nmax+3; st=np.zeros((2,2,K)); st[0,0,0]=1.0
    res={}; Sn=0.0   # Sn = sum over B_n^2 of FS, scaled by 1/(N_n^2)
    # new pairs at level m: those of B_m^2 not in B_{m-1}^2; FS = max(m-?..) computed as m+W_m since i<=m+1 is the full range
    prevN2=1.0; Sn=1.0; res[1]=0.0; lam=1.0
    for n in range(1,nmax):
        new=np.zeros_like(st); newold=np.zeros_like(st)
        for a in (0,1):
            for b in (0,1):
                for x,a2 in T[a]:
                    for y,b2 in T[b]:
                        d=x+y-1; z=st[a,b]; tgt=np.zeros(K)
                        if d==0: tgt=z.copy()
                        elif d==1: tgt[1:]=z[:-1]
                        else: tgt[:-1]=z[1:]; tgt[0]+=z[0]
                        new[a2,b2]+=tgt
                        if (x,a2)==(a,0) and (y,b2)==(b,0): newold[a2,b2]+=tgt  # both successors are c itself: pair already in B_n^2
        m=n+1; fresh=new-newold
        def fsum(arr):  # sum of m+W_m
            t=0.
            for a in (0,1):
                for b in (0,1):
                    t+=float((arr[a,b]*(m+np.maximum(0,np.arange(K)+a+b-1))).sum())
            return t
        Sn=Sn+fsum(fresh); N2=new.sum(); 
        if m in want or m<=7: res[m]=(Sn/N2-m, fsum(new)/N2-m)
        st=new/N2; Sn/=N2
    return res
rs=series(1500,{20,50,100,200,500,1000,1500})
for n in range(2,7): assert abs(rs[n][0]-float(brute[n]))<1e-9
print("D: n -> (E[FS]-n, E[max_{i<=n+1}Y_i]-n)"); print("\n".join(f"{k} {v}" for k,v in rs.items()))
