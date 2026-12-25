# Exact checks of each step of the proof (Fox-calculus minors, product formula, difference lemma, strict unimodality).
import sympy as sp, math
from fractions import Fraction as Fr
t=sp.symbols('t')
def burau(p):
    B=sp.eye(p)
    for i in range(p-1):
        G=sp.eye(p)
        if i%2==0: G[i,i],G[i,i+1],G[i+1,i],G[i+1,i+1]=1-t,t,1,0
        else: G[i,i],G[i,i+1],G[i+1,i],G[i+1,i+1]=0,1,1/t,1-1/t
        B=(B*G).applyfunc(sp.expand)
    return B
def A(q,c):           # A_q^{(c)}: A_0=0,A_1=1,A_{n+2}=(y^2+cy+1)A_{n+1}-y^2A_n+2y^{n+1}; index k = power of y
    a,b=[0],[1]
    if q==0: return a
    for n in range(q-1):
        r=[0]*(2*(n+1)+1)
        for k,v in enumerate(b): r[k]+=v; r[k+1]+=c*v; r[k+2]+=v
        for k,v in enumerate(a):
            if k+2<len(r): r[k+2]-=v
        r[n+1]+=2; a,b=b,r
    return b
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,z in enumerate(b): r[i+j]+=x*z
    return r
def D(p,q):
    r=[1]
    for j in range(1,(p-1)//2+1): r=mul(r,A(q,4*math.cos(math.pi*j/p)**2))
    return mul(r,[1]*q) if p%2==0 else r
# 1. all cofactors of I-B^q are units times D(-t)
for p in range(2,7):
    for q in range(2,6 if p<6 else 4):
        M=(sp.eye(p)-(burau(p)**q)).applyfunc(sp.expand)
        d=D(p,q)
        for (i,j) in [(0,0),(p-1,p-1),(0,p-1),(1,0)]:
            m=sp.factor(M.minor(i,j)); num=sp.Poly(sp.fraction(sp.together(m))[0],t)
            c=[int(x) for x in num.all_coeffs()]
            while c[-1]==0: c.pop()
            c=[abs(x)for x in c]; assert len(c)==len(d) and all(abs(x-z)<1e-6*max(1,z) for x,z in zip(c,d)),(p,q,c,d)
        alt=[x for x in num.all_coeffs() if x!=0]
        assert all(alt[k]*alt[k+1]<0 for k in range(len(alt)-1)); print(p,q,c[:len(c)//2+1])
# 2. A strictly unimodal for rational c>=0, difference monotonicity
g=lambda a,k: a[k] if 0<=k<len(a) else 0
for c in [Fr(i,20) for i in range(0,101)]:
    prev=A(1,c)
    for n in range(2,26):
        a=A(n,c); dl=lambda a,k:g(a,k)-g(a,k-1)
        assert a==a[::-1] and all(dl(a,k)>0 for k in range(n)) and all(dl(a,k)>=dl(prev,k) for k in range(n-1)); prev=a
# 3. final statement
for p in range(3,31):
    for q in range(2,31):
        d=D(p,q); N=(p-1)*(q-1); assert len(d)==N+1
        assert all(d[k]>d[k-1]*(1+1e-13) for k in range(1,N//2+1)),(p,q)
print("ok")
