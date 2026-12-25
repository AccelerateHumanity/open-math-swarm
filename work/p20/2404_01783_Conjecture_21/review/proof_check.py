"""Independent recheck of the key facts in solution.lean (review, part PROOF)."""
import re, sys, itertools, math
from fractions import Fraction as F
import sympy as sp, mpmath as mp
src=open(sys.argv[1]).read()
t=sp.symbols('t')
def euler(n): # from the explicit alternating sum, not the recurrence
    return [sum((-1)**j*math.comb(n+1,j)*(k+1-j)**n for j in range(k+1)) for k in range(n)]
def ev(c,x):
    r=0
    for a in reversed(c): r=r*x+a
    return r
# 1. brute force: even/odd excedance counts = (A_n +- (1-t)^(n-1))/2
for n in range(1,9):
    cnt={1:[0]*n,-1:[0]*n}
    for p in itertools.permutations(range(n)):
        s=1; seen=[0]*n
        for i in range(n):
            if not seen[i]:
                j=i;l=0
                while not seen[j]: seen[j]=1;j=p[j];l+=1
                if l%2==0: s=-s
        cnt[s][sum(p[i]>i for i in range(n))]+=1
    A=euler(n); D=[(-1)**k*math.comb(n-1,k) for k in range(n)]
    assert cnt[1]==[(a+d)//2 for a,d in zip(A,D)] and cnt[-1]==[(a-d)//2 for a,d in zip(A,D)]
    if n==5: print('n=5 even',cnt[1],'odd',cnt[-1])
print('1. brute force n<=8 ok')
# 2. exact number of real zeros (Sturm), with multiplicity
def nreal(p):
    return sum(m*q.count_roots() for q,m in sp.Poly(p,t).factor_list()[1])
for n in range(2,41):
    A=euler(n);r=[]
    for s in (1,-1):
        c=[(a+s*(-1)**k*math.comb(n-1,k))//2 for k,a in enumerate(A)]
        p=sp.Poly(c[::-1],t); r.append((p.degree(),nreal(p)))
    bad=[x for x in r if x[0]!=x[1]]
    if bad: print('   not real-rooted at n =',n,'(even,odd)=(deg,#real):',r)
print('2. Sturm counts 2<=n<=40 done')
# 3. the table
rows={int(a):[tuple(map(int,q)) for q in re.findall(r'\((\d+), (\d+)\)',b)] for a,b in re.findall(r'^  \| (\d+) => \[(.+)\]$',src,re.M)}
assert sorted(rows)==list(range(6,45))
for n,L in rows.items():
    assert len(L)>=(n+1)//2-1
    x=[F(*q) for q in L]; assert all(a<b for a,b in zip(x,x[1:])) and 0<x[0] and x[-1]<1
    A=euler(n)
    for k,y in enumerate(x,2): assert (-1)**(k-1)*ev(A,-y)>(1+y)**(n-1),(n,k)
print('3. table 6..44 ok, exact')
# 4. explicit points for n>=45, high precision, plus the intermediate inequalities
mp.mp.dps=400
mn=mp.inf; mT=0; mrad=0
for n in list(range(45,131))+[200,257,300]:
    A=euler(n); prev=mp.mpf(0); p=n+1
    for k in range(2,p//2+1):
        if 4*k*k<=p:
            x=mp.sqrt((mp.mpf(k-1)/(k+1))**n); r=(1-mp.mpf(1)/k**2)**(mp.mpf(n)/2); assert r<=0.25
            assert (-1)**(k-1)*ev(A,-x)>(1+x)**(n+1)
        else:
            th=(k*mp.pi-mp.pi/6)/p; x=mp.exp(-mp.pi*mp.cot(th)); S=mp.sin(th)
            V=-x*0+x*ev(A,-x)/(1+x)**(n+1)*(-1)   # sum m^n(-x)^m
            assert (-1)**k*V>0.25
            T=V*mp.pi**p/(mp.factorial(n)*S**p)-2*mp.cos(p*th)
            assert abs(T)<=1/(p*S**2)<=mp.mpf(144)/121; mT=max(mT,abs(T))
            q=mp.pi**2/S**2/p; assert q<=5; mrad=max(mrad,q)
        assert prev<x<1; prev=x
        mn=min(mn,(-1)**(k-1)*ev(A,-x)/(1+x)**(n-1))
print('4. n in 45..130,200,257,300 ok; min ratio',mp.nstr(mn,6),'max|T|',mp.nstr(mT,5),'max pi^2/(p sin^2)',mp.nstr(mrad,5))
# 5. factorial inequality: base case and range
assert all((5*(n+1))**(n+1)<=(2*math.factorial(n))**2 for n in range(45,400))
print('5. factorial bound ok; first n where it holds:',next(n for n in range(1,99) if (5*(n+1))**(n+1)<=(2*math.factorial(n))**2))
