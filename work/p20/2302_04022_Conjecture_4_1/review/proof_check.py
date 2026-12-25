# Independent recheck (does not use Murnaghan-Nakayama or solution/check.py).
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import factorial, comb
import sympy as sp
def sgn(p):
    s=1;seen=set()
    for i in range(len(p)):
        l=0
        while i not in seen: seen.add(i); i=p[i]; l+=1
        if l and l%2==0: s=-s
    return s
mul=lambda p,q: tuple(p[i] for i in q)          # p after q
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
# 1. characters on (k,1^c) from the determinantal formula chi=sum_w sgn(w) perm.char(M^{la+w-id})
def permchar(al,k,c):                            # orbits of ordered set partitions fixed by a k-cycle
    if min(al)<0: return 0
    def multi(a):
        if min(a)<0: return 0
        r=factorial(sum(a))
        for x in a: r//=factorial(x)
        return r
    if k==1: return multi(al)
    return sum(multi([x-k*(i==j) for i,x in enumerate(al)]) for j in range(len(al)))
def chi(la,k):
    m=len(la); n=sum(la)
    return sum(sgn(w)*permchar([la[i]+w[i]-i for i in range(m)],k,n-k) for w in permutations(range(m)))
def closed(n,k):
    c=n-k;e=(-1)**(k-1)
    return (F(c-1,n-1),F(e*(c*(c-3)+2*(k==2)),n*(n-3)),F(c*(c-2)*(c-4)-3*(k==3),n*(n-2)*(n-4)))
for n in range(7,61):
    for k in range(2,n):
        e=(-1)**(k-1)
        v=(F(chi((n-1,1),k),chi((n-1,1),1)),F(e*chi((n-2,2),k),chi((n-2,2),1)),F(chi((n-3,2,1),k),chi((n-3,2,1),1)))
        assert v==closed(n,k),(n,k)
print("1 closed forms ok via determinantal formula, 7<=n<=60, 2<=k<=n-1")
# 2. n=7: honest Young symmetrizers y=(row sum)(signed column sum), as in the Lean definition
n=7; S=list(permutations(range(n)))
def cells(la): return [(i,j) for i,r in enumerate(la) for j in range(r)]
E=lambda r,g,u,v:int(r[g[u]]==v)
def d1(r,g,a,b): return E(r,g,b,1)-E(r,g,a,1)
def d2(r,g,a,b,p,q): return (E(r,g,b,1)-E(r,g,a,1))*(E(r,g,q,1)-E(r,g,p,1))
def d3(r,g,a,b,w,p,q):
    e=lambda u,v:E(r,g,u,v)
    return (e(w,2)*e(b,1)-e(w,2)*e(a,1)-e(b,2)*e(w,1)-e(a,2)*e(b,1)+e(b,2)*e(a,1)+e(a,2)*e(w,1))*(e(q,1)-e(p,1))
for idx,la in enumerate([(6,1),(2,2,1,1,1),(4,2,1)]):
    T=cells(la); at={x:i for i,x in enumerate(T)}; r=[x[0] for x in T]; c=[x[1] for x in T]
    R=[p for p in S if all(r[p[i]]==r[i] for i in range(n))]; C=[p for p in S if all(c[p[i]]==c[i] for i in range(n))]
    y={}
    for p in R:
        for q in C:
            g=mul(p,q); y[g]=y.get(g,0)+sgn(q)
    if idx==0: d=lambda g:d1(r,g,at[0,0],at[1,0])
    if idx==2: d=lambda g:d3(r,g,at[0,0],at[1,0],at[2,0],at[0,1],at[1,1])
    if idx==1: d=lambda g:sgn(g)*d2(c,inv(g),at[0,0],at[0,1],at[1,0],at[1,1])
    assert all(y.get(g,0)==d(g) for g in S)
    sq={}
    for a in y.items():
        for b in y.items():
            g=mul(a[0],b[0]); sq[g]=sq.get(g,0)+a[1]*b[1]
    h=sq[tuple(range(n))]; dim=F(factorial(n),h)
    assert all(sq.get(g,0)==h*y.get(g,0) for g in S) and dim==(chi((6,1),1),chi((5,2),1),chi((4,2,1),1))[idx]
    for k in range(2,n):
        s=tuple((i+1)%k if i<k else i for i in range(n)); si=inv(s)
        assert F(sum(y.get(mul(inv(x),mul(si,x)),0) for x in S),factorial(n))==closed(n,k)[idx]
print("2 n=7: symmetrizer coefficients = d-functions, y^2=h y, n!/h = dim, trace formula = closed forms")
# 3. pattern counts and the assembled sums, symbolically and by brute force
N,k=sp.symbols('N k'); c=N-k; ff=lambda m: sp.ff(N,m)
def sums(k2,k3):
    I2,I3=int(k2),int(k3); K=2 if k2 else 3 if k3 else k; c=N-K
    P2=0 if k2 else K; P3=0 if k2 or k3 else K; PP=0 if k2 else K*(K-3); P2P=0 if k2 or k3 else K*(K-4)
    s1=c/ff(1)-K/ff(2)
    s2=(c*(c-1)+2*I2)/ff(2)-2*(K*c+P2)/ff(3)+2*PP/ff(4)
    s3=(c*(c-1)*(c-2)-3*I3)/ff(3)-3*(K*c*(c-1)-P3)/ff(4)+3*(PP*c-P2P)/ff(5)
    return [sp.simplify(sp.expand_func(x)) for x in (s1-(c-1)/(N-1), s2-(c*(c-3)+2*I2)/(N*(N-3)), s3-(c*(c-2)*(c-4)-3*I3)/(N*(N-2)*(N-4)))]
assert sums(0,0)==sums(1,0)==sums(0,1)==[0,0,0]
for n_ in range(5,11):
    for K in range(2,n_):
        t=lambda i:(i+1)%K if i<K else i
        X=range(n_); inj=lambda *a:len(set(a))==len(a); cc=n_-K
        assert sum(inj(a,t(a),b,t(b)) for a in X for b in X)==(0 if K==2 else K*(K-3))
        assert sum(inj(a,t(a),t(t(a)),b,t(b)) for a in X for b in X)==(0 if K<4 else K*(K-4))
        assert sum(inj(a,t(a),t(t(a)),t(t(t(a)))) for a in X)==(0 if K<4 else K)
        assert sum(inj(a,t(a),b,d) and t(b)==b and t(d)==d for a in X for b in X for d in X)==K*cc*(cc-1)
        assert sum(inj(a,t(a),b,t(b),d) and t(d)==d for a in X for b in X for d in X)==(0 if K==2 else K*(K-3))*cc
print("3 pattern counts and sums ok")
# 4. key identity, symbolically, and the estimates' polynomial identities
e,u,v=sp.symbols('e u v'); n=N
A=(c-1)/(n-1);B=e*(c*(c-3)+2*u)/(n*(n-3));Z=(c*(c-2)*(c-4)-3*v)/(n*(n-2)*(n-4));R=(2*n-5)*(n-5)/(3*(n-3));K=(2*n-5)*(n-5)*n/(n-1)
assert sp.simplify(3*n*(n-3)*((B-Z)+R*(A-Z))-(3*e*(c*(c-3)+2*u)-2*c*(c-2)*(c-4)+6*v+K*(c-1)))==0
assert sp.expand(-3*c*(c-3)-2*c*(c-2)*(c-4)+c*(c-1)*(2*c-7))==0
assert sp.expand((2*n-5)*(n-5)-(n-2)*(2*n-11)-3)==0
assert sp.simplify((B-Z).subs({e:-1,u:0,v:0,k:n-1})-(2*n-5)*(n-5)/(n*(n-2)*(n-3)*(n-4)))==0
print("4 identities ok")
# 5. conjecture directly, all admissible I
for n in range(7,18,2):
    w={k:comb(n,k)*factorial(k-1) for k in range(2,n)}; q=n*(n-1)*(n-2)*(n-3)*(n-4)
    V={k:[int(x*q)*w[k] for x in closed(n,k)] for k in w}
    ks=list(range(2,n-1)); acc=[V[n-1]]
    for k_ in ks: acc+= [[a+b for a,b in zip(x,V[k_])] for x in acc]
    assert len(acc)==2**(n-3) and all(z<max(a,b) for a,b,z in acc)
    print("5 n =",n,"all",len(acc),"sets I ok")
