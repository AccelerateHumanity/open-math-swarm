"""Independent recheck of the proof (own code).
A. A_n^+- from all permutations, n<=9, by the definition: generating function, reciprocity,
   lowest power, and exact real-root count (Sturm, sympy) for n<=9.
B. The 47 point lists of solution.lean: order and signs in exact rational arithmetic.
C. n = 50..160: rational approximations of the points of the proof give strict sign changes in
   exact integer arithmetic, and the root count is completed (an exact proof for each such n).
D. Every individual inequality of the two ranges, in floating point with 60+ digits, sampled n."""
import re,sys,os
from fractions import Fraction as F
from itertools import permutations
from math import comb
from mpmath import mp,mpf,pi,exp,tan,sin,cos,factorial,floor
import sympy as sp
def s(e): return 1 if e==1 else 2
def rs(n): return (-1)**(n*(n-1)//2)
def poly(n,e):   # coefficients t^0..t^(n+1) of 2A
    h=(n+1)//2
    b=[(-1)**i*comb(n+1,i) for i in range(n+2)]
    v=[k**n+e*k**h for k in range(n+2)]
    return [sum(b[i]*v[k-i] for i in range(k+1)) for k in range(n+2)]
x=sp.symbols('x')
for n in range(1,10):
    c={1:[0]*(n+2),-1:[0]*(n+2)}
    for w in permutations(range(n)):
        seen=[0]*n; sg=1
        for i in range(n):          # sign from cycle type
            if not seen[i]:
                L=0;j=i
                while not seen[j]: seen[j]=1;j=w[j];L+=1
                if L%2==0: sg=-sg
        c[sg][1+sum(w[i+1]<w[i] for i in range(n-1))]+=1
    for e in (1,-1):
        assert [2*a for a in c[e]]==poly(n,e)
        assert c[e]==c[e*rs(n)][::-1]
        assert all(a==0 for a in c[e][:s(e)])
        if any(c[e]):
            P=sp.Poly(c[e][::-1],x)
            cnt=sum(m*sp.Poly(f,x).count_roots() for f,m in sp.factor_list(P)[1])
            assert cnt==P.degree(),(n,e)
print("A ok: n<=9",flush=True)
def num(c,a,b):  # sign-carrying integer b^(deg) * P(-a/b)
    r=0;p=1
    for y in reversed(c): r=r*(-a)+y*p; p*=b
    return r
def certify(n,q):
    h=(n+1)//2
    assert len(q)==h and all(0<a<b for a,b in q) and all(a*d<c*b for (a,b),(c,d) in zip(q,q[1:]))
    for e in (1,-1):
        c=poly(n,e); assert c[n+1]==0 or s(e*rs(n))==0
        deg=max(i for i in range(n+2) if c[i])
        assert deg<=n+1-s(e*rs(n)) and not any(c[:s(e)])
        for j in range(s(e),h+1): assert (-1)**j*num(c,*q[j-1])>0,(n,e,j)
        assert s(e)+(h-s(e))+(h-s(e*rs(n)))>=deg-1
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
L=re.findall(r'lemma chk_(\d+) : chk (\d+) \[(.*?)\] = true',src); got=set()
for a,b,l in L:
    assert a==b; certify(int(a),[tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+)\)',l)]); got.add(int(a))
assert got==set(range(3,50)); print("B ok: n=3..49",flush=True)
def pts(n):
    h=(n+1)//2; o=[]
    for j in range(1,h+1):
        th=j*pi/(n+1) if 2*j<=n else pi/2-pi/(6*(n+1))
        o.append((mpf(n)/j,None) if 4*j*j<=n else (pi/tan(th),th))
    return o
for n in range(50,161):
    mp.prec=400+4*n; K=2*n+200
    certify(n,[(int(floor(exp(-u)*mpf(2)**K)),2**K) for u,_ in pts(n)])
print("C ok: n=50..160",flush=True)
def S(k,q,N):
    r=mpf(0); p=mpf(1)
    for i in range(N): r+=mpf(i)**k*p; p*=-q
    return r
m=dict(up=0,dn=0,low=0,high=0,main=9,polen=0,poleh=0,P=0,pert=0,sig=9,tot=9)
for n in (50,51,52,53,63,64,65,99,100,101,143,144,145,200,201):
    mp.dps=80+2*n; h=(n+1)//2
    for j,(u,th) in enumerate(pts(n),1):
        q=exp(-u)
        if th is None:
            a=lambda i:mpf(i)**n*q**i
            for i in range(j,j+40): m['up']=max(m['up'],a(i+1)/a(i))
            for i in range(1,j): m['dn']=max(m['dn'],a(i)/a(i+1))
            for e in (1,-1):
                if j<s(e): continue
                b=lambda i:(mpf(i)**n+e*mpf(i)**h)*(-q)**i
                m['low']=max(m['low'],abs(sum(b(i) for i in range(j)))/a(j))
                m['high']=max(m['high'],abs(sum(b(i) for i in range(j+1,j+400)))/a(j))
                m['main']=min(m['main'],(-1)**j*b(j)/a(j))
        else:
            r=pi/sin(th); sg=sin(th)**2
            def Sx(k):  # Eulerian-type exact closed form through polynomials
                c=[sum((-1)**i*comb(k+1,i)*(t-i)**k for i in range(t+1)) for t in range(k+1)]
                v=mpf(0)
                for y in reversed(c): v=v*(-q)+y
                return v/(1+q)**(k+1)
            X=r**(n+1)*Sx(n)/factorial(n); Y=r**(h+1)*Sx(h)/factorial(h)
            m['polen']=max(m['polen'],abs(X-2*cos((n+1)*th))*sg*(n+1))
            m['poleh']=max(m['poleh'],abs(Y-2*cos((h+1)*th))*sg*(h+1))
            P=factorial(h)/factorial(n)*r**(n-h); m['P']=max(m['P'],P); m['pert']=max(m['pert'],abs(P*Y))
            m['sig']=min(m['sig'],sg*(n+1)**2/n)
            m['tot']=min(m['tot'],(-1)**j*X-abs(P*Y))
print("D extremes (proof bounds: up<=.368 dn<=.136 low<=.35 high<=.60 main>=.98 polen,poleh<=1 P<=.06 pert<=.25 sig>=1 tot>0)")
print({k:float(v) for k,v in m.items()})
