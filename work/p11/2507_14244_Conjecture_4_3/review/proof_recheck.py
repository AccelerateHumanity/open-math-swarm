"""Independent recheck of the proof of Conjecture 4.3 (arXiv:2507.14244).
Part A: least n with f(n)=k, exact integers, for alpha=(r+sqrt d)/b, computed from the definition of f.
Part B: same for alpha = cube roots etc. (integers via big rational enclosures).
Part C: the 'jump' claim: along multiples of n0 with small errors, EVERY crossing from f<=k-1 to f>k
        lands with 0 < v'-k/alpha < 3*eta and 0 <= u' < eta, no wrap in v and one wrap in u.
Part D: Step 2 executed constructively on examples: N=1+j*n has f(N)=k."""
from math import isqrt, gcd, floor
from fractions import Fraction as F
def fl(A,B,d,c):            # floor((A+B*sqrt d)/c), c>0, d nonsquare
    s=isqrt(B*B*d)
    if B<0: s=-s-1
    return (A+s)//c
evals=0; cnt=0; worst=(0,)
for d in range(2,48):
    if isqrt(d)**2==d: continue
    for b in range(1,10):
        for r in range(-25,26):
            fa=fl(r,1,d,b)
            if fa<1 or fa>9: continue
            need=set(range(1,fa+1)); n=0
            while need:
                n+=1
                if n>200000: print("MISSING",d,b,r,need); break
                m=fl(r*n,n,d,b)
                v=fl((r*r+d)*n,2*r*n,d,b*b)-fl(r*m,m,d,b)
                if v in need:
                    need.discard(v)
                    if n>worst[0]: worst=(n,(r,d,b),v)
            cnt+=1; evals+=n
print("A: parameters",cnt,"evaluations",evals,"worst least n",worst)
# rational enclosures, 80 digits
P=10**80
def root(m,k):              # floor(m^(1/k)*P)
    lo,hi=0,(m+1)*P
    while hi-lo>1:
        c=(lo+hi)//2
        if c**k<=m*P**k: lo=c
        else: hi=c
    return lo
def ffl(x,e):               # floor of an enclosure numerators/P**e, must agree
    a,b=x[0]//P**e,x[1]//P**e
    assert a==b; return a
al={}
for m in (2,3,5,7,10,11,29,100,341,342,344): al['cbrt%d'%m]=(root(m,3),root(m,3)+1)
for m in (2,3,5,6,7,8,10,63,65,80,82): al['sqrt%d'%m]=(root(m,2),root(m,2)+1)
pi=31415926535897932384626433832795028841971693993751058209749445923078164062862089986
al['pi']=(pi//100,pi//100+1)
def fA(x,n,sq=None):
    m=ffl((x[0]*n,x[1]*n),1)
    return (sq*n if sq else ffl((x[0]**2*n,x[1]**2*n),2))-ffl((x[0]*m,x[1]*m),1)
w=(0,)
for name,x in al.items():
    need=set(range(1,x[0]//P+1)); n=0
    while need:
        n+=1
        if n>200000: print("MISSING",name,need); break
        v=fA(x,n,int(name[4:]) if name[:4]=='sqrt' else None)
        if v in need:
            need.discard(v); w=max(w,(n,name,v))
print("B:",len(al),"parameters, worst",w)
# C, D use Fractions of a 80-digit approximation; margins are far above 1e-70
jumps=0; bad=0; minfs=0
def fr(x): return x-floor(x)
ex=[('phi+1',F(P+root(5,2),2*P)+1)]+[(n,F(al[n][0],P)) for n in ('sqrt7','sqrt65','cbrt29','cbrt100','pi','sqrt10')]
ex+=[('(16+r57)/4',F(16*P+root(57,2),4*P)),('4+r2',4+F(root(2,2),P))]
for name,a in ex:
    b=F(int(name[4:])) if name[:4]=='sqrt' else a*a; eta=1/(2*(a+1))
    seen=0
    for n0 in range(1,4000):
        d1=fr(a*n0); d2=fr(b*n0); d2-= (d2>F(1,2))
        if not(0<d1<eta and abs(d2)<eta): continue
        seen+=1
        if seen>12: break
        v,u=d1,fr(b*n0)
        for j in range(1,400):
            v2,u2=fr(a*n0*(j+1)),fr(b*n0*(j+1))
            for k in range(1,floor(a)+1):
                if a*v-u<=k-1 and a*v2-u2>k:
                    jumps+=1
                    e=max(d1,abs(d2))
                    if not(0<v2-k/a<=3*e and 0<=u2<=e and v2==v+d1 and u2==u+d2-1): bad+=1
            v,u=v2,u2
print("C: jumps tested",jumps,"violations",bad)
okD=0;fail=[]
for name,a in ex:
    b=a*a; U=fr(b) if name[:4]!='sqrt' else F(0)
    if U==0: continue
    for k in range(1,floor(a)+1):
        lo=(k-1+U)/a; hi=min(F(1),(k+U)/a)
        assert lo<hi
        j=1
        while True:
            x=fr(a+j*k/a)
            if lo<x<hi: break
            j+=1
        mu=min(x-lo,hi-x,x,1-x,U,1-U)
        # is there n with orbit within mu/((a+1)j) of (k/a,0)?  (only guaranteed if f misses k)
        eps=mu/((a+1)*j); fa,fb,fk=float(a),float(b),float(k/a)
        for n in range(1,300000):
            t=(fa*n-fk)%1.0
            if min(t,1-t)<float(eps):
                s=(fb*n)%1.0
                if min(s,1-s)<float(eps):
                    N=1+j*n; val=floor(b*N)-floor(a*floor(a*N))
                    (okD:=okD+1) if val==k else fail.append((name,k,N,val)); break
print("D: constructed N verified",okD,"fail",fail)
