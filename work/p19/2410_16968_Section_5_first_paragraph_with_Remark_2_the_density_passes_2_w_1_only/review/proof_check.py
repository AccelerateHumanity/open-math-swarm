"""Independent recomputation for the PROOF review (does not import check.py).
A) density from the definition: marked positions in all words of length n, all orders (sigma=2,k=2) or
   a random sample of orders, against the gamechanger count;
B) average of gamechanger probability over all words of length w+k against 2/(w+1)+Dev/sigma^(w+k),
   with Dev from the triple sum (period, left, right) and also from the recurrence;
C) the symbolic identities and coefficient signs used for sigma>=6 (and the sum of rho_1..rho_8);
D) crossing point and monotonicity of T for sigma=2..150."""
from fractions import Fraction as F
from itertools import product, permutations
import math, random, sympy as sp
random.seed(5)
def prim(s,n):
    P=[0]*(n+1)
    for i in range(1,n+1):
        P[i]=s**i-sum(P[d] for d in range(1,i//2+1) if i%d==0)
    return P
def T(P,s,w):
    r=lambda p:1-F(P[p],s**p)
    return w+w*s*r(w+1)-sum(r(p)*(2*s+(w-2*p)*(s-1)) for p in range(1,w+1))
def ee(s,m): return 1 if m==0 else s**m-s**(m-1)
def Dev_triple(P,s,w):
    return sum(P[p]*ee(s,a)*ee(s,c)*(F(1 if c==0 else 2,p+a+c)-F(2,w+1))
        for p in range(1,w+1) for a in range(w-p+1) for c in range(w-p-a+1))
def Dev_list(s,n):
    P=prim(s,n+1); D=[None,F(0)]
    for w in range(1,n): D.append(D[w]+s**w*T(P,s,w)/((w+1)*(w+2)))
    return P,D
# A
def marked(v,rho,k,w):
    n=len(v); r=[rho[v[i:i+k]] for i in range(n-k+1)]
    return {min(range(j,j+w),key=lambda i:(r[i],i)) for j in range(n-(w+k-1)+1)}
def gc_count(rho,s,k,w):
    c=0
    for v in product(range(s),repeat=w+k):
        r=[rho[v[i:i+k]] for i in range(w+1)]
        c+= r[0]==min(r) or all(r[w]<x for x in r[:w])
    return c
def checkA(s,k,w,orders,ms):
    for rho in orders:
        g=F(gc_count(rho,s,k,w),s**(w+k))
        for m in ms:
            n=m+w+k-1
            tot=sum(len(marked(v,rho,k,w)) for v in product(range(s),repeat=n))
            assert F(tot,s**n)==1+m*g
km=list(product(range(2),repeat=2))
allo=[dict(zip(km,p)) for p in permutations(range(4))]
checkA(2,2,2,allo,range(0,7))
_,D2=Dev_list(2,8)
assert sum(F(gc_count(r,2,2,2),16) for r in allo)/24==F(2,3)+D2[2]/16
km=list(product(range(2),repeat=3))
allo3=[dict(zip(km,p)) for p in permutations(range(8))]
for w in (2,3):
    assert sum(gc_count(r,2,3,w) for r in allo3)/F(40320*2**(w+3))==F(2,w+1)+D2[w]/2**(w+3)
checkA(2,3,3,random.sample(allo3,6),range(0,5))
km=list(product(range(3),repeat=2))
checkA(3,2,2,[dict(zip(km,random.sample(range(9),9))) for _ in range(6)],range(0,4))
print("A ok: definition = gamechanger fraction; average over all orders (sigma=2,k=2,3) = formula")
# B
nb=0
for s in (2,3,4,5):
    P,D=Dev_list(s,14)
    for w in range(1,15): assert Dev_triple(P,s,w)==D[w]
    for k in range(1,12):
        for w in range(1,k+1):
            if s**(w+k)>300000: continue
            t={}
            for v in product(range(s),repeat=w+k):
                K=[v[i:i+k] for i in range(w+1)]
                key=(1 if K[w] in K[:w] else 2,len(set(K))); t[key]=t.get(key,0)+1
            assert sum(F(a*c,b) for (a,b),c in t.items())/s**(w+k)==F(2,w+1)+D[w]/s**(w+k); nb+=1
print("B ok:",nb,"triples (sigma,k,w); triple sum = recurrence for sigma<=5,w<=14")
# C
s,t=sp.symbols('s t')
Ps=[0]*12
for i in range(1,12): Ps[i]=sp.expand(s**i-sum(Ps[d] for d in range(1,i) if i%d==0))
rho=[None]+[sp.expand(1-Ps[i]/s**i) for i in range(1,12)]
assert sp.simplify(s*sum(rho[1:9])-(1+2/s+1/s**2+3/s**3-1/s**4+1/s**5))==0
low=(s-1)/s*(1+2/s+1/s**2+2/s**3)
assert sp.simplify(low-1-1/s**3-(s**3-s**2-2)/s**4)==0 and low.subs(s,2)==sp.Rational(5,4)
def Ts(w): return w+w*s*rho[w+1]-sum(rho[p]*(2*s+(w-2*p)*(s-1)) for p in range(1,w+1))
def coeffs(e): return sp.Poly(sp.expand(e.subs(s,t+6)),t).all_coeffs()
for w in range(1,11):
    n=sp.expand(sp.expand(Ts(w))*s**w)
    print("  T(%d)*s^%d ="%(w,w),n)
    assert min(coeffs(n))>=0 and min(coeffs(3*s**w-n))>=0
U=lambda w: w-sum(rho[p]*(2*s+(w-2*p)*(s-1)) for p in range(1,11))
print("  U(2s+8) =",sp.expand(U(2*s+8)))
assert min(coeffs(sp.expand((U(2*s+8)-10/s**4)*s**9)))>=0
UP=lambda w: U(w)+2*w/s**9+5*w/s**5
c7=coeffs(sp.expand(UP(2*s+7)*s**9)); assert min(c7)>=0
Q=lambda a,b:sp.Rational(a,b)
comb=Q(7,5)/s**2+Q(5,4)/s**2*UP(2*s+7)+Q(6,5)/s*UP(2*s+8)+UP(2*s+9)
N=coeffs(sp.expand(-20*comb*s**11)); print("  N(t) =",N); assert min(N)>0
for num,den,r in (((2*s+10)*(2*s+11),(2*s+7)*(2*s+8),Q(7,5)),((2*s+10)*(2*s+11),(2*s+8)*(2*s+9),Q(5,4)),((2*s+10)*(2*s+11),(2*s+9)*(2*s+10),Q(6,5))):
    assert min(coeffs(r*den-num))>=0
print("C ok")
# D
for q in range(2,151):
    n=max(60,2*q+45); P=prim(q,n+1)
    r=[None]+[F(P[p],q**p) for p in range(1,n+1)]; r=[None]+[1-x for x in r[1:]]
    S=F(0);Sp=F(0);Tv=[None];d=F(0);sg=[None,0]
    for w in range(1,n):
        S+=r[w];Sp+=w*r[w]
        tw=w+w*q*r[w+1]-(2*q+w*(q-1))*S+2*(q-1)*Sp
        Tv.append(tw); d=d/q+tw/q/((w+1)*(w+2)) # d = Dev(w+1)/q^(w+1)
        sg.append((d>0)-(d<0))
    W=17 if q<=3 else 19 if q==4 else 2*q+10
    assert all(x==1 for x in sg[2:W]) and all(x==-1 for x in sg[W:])
    lo=10 if q>=5 else 16
    assert all(Tv[w+1]<Tv[w] for w in range(lo,n-1))
    assert W==min(w for w in range(2,n+1) if sg[w]<0)
    if q in (2,3,4,5): print("  sigma",q,"Dev(W-1),Dev(W) =",*Dev_list(q,W)[1][-2:]," T increases at",[w for w in range(1,n-1) if Tv[w+1]>=Tv[w]])
print("D ok: sigma=2..150, w up to max(60,2sigma+45)")
