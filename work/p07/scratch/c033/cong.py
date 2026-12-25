# exact checks of the congruences in arXiv 2603.29973 section 2 (trinomial sums) mod p^2
from sympy import primerange, legendre_symbol as leg
from math import comb, isqrt
def rep(N,a,b):
    return [(x,y) for x in range(isqrt(N//a)+1) for y in [isqrt((N-a*x*x)//b)] if a*x*x+b*y*y==N]
def sums(p,b,c,B,C,m):
    # T via three-term recurrence is not division-free; use polynomial formula with exact ints for k<p
    N=2*p; M=p*p
    def T(b,c,N):
        t=[1,b]; d=b*b-4*c
        for n in range(1,N): t.append(((2*n+1)*b*t[n]-n*d*t[n-1])//(n+1))
        return t
    t=T(b,c,p); u=T(B,C,2*p); im=pow(m,-1,M); z=1; cb=1; s=s1=0
    for k in range(p):
        v=cb*t[k]*u[2*k]%M*z%M; s+=v; s1+=k*v
        cb=cb*2*(2*k+1)//(k+1); z=z*im%M
    return s%M,s1%M
L=lambda a,p: leg(a%p,p) if a%p else 0
def circ(p):
    M=p*p
    if p%4==3: return 0
    x,y=[r for r in rep(p,1,1)][0]
    if p%12==1:
        if x%3==0:x,y=y,x
        return 4*x*x-2*p
    if (x-y)%3: y=-y
    return 4*x*y
def f5(p):
    if L(-5,p)==-1: return 0
    if p%20 in(1,9): return 4*rep(p,1,5)[0][0]**2-2*p
    return 2*p-2*rep(2*p,1,5)[0][0]**2
def f7(p):
    if L(-6,p)==-1:return 0
    if p%24 in(1,7): r=4*rep(p,1,6)[0][0]**2-2*p
    else: r=8*rep(p,2,3)[0][0]**2-2*p
    return r*L(-1,p)
def f8(p):
    if L(-10,p)==-1:return 0
    if L(5,p)==1:r=4*rep(p,1,10)[0][0]**2-2*p
    else:r=2*p-8*rep(p,2,5)[0][0]**2
    return r*L(p,13)
def f12(p):
    if L(-2,p)==-1:return 0
    return L(33,p)*(4*rep(p,1,2)[0][0]**2-2*p)
cases={'05':((3,-4,1,-1,-100),f5,{5}),'07':((10,9,2,9,1024),f7,{3}),'08':((17,16,9,4,16900),f8,{5,13}),
'09':((13,12,7,3,74**2),lambda p:L(p,37)*circ(p),{37}),'10':((25,24,14,-3,104**2),lambda p:L(p,13)*circ(p),{13}),
'11':((31,-32,7,1,2700),lambda p:L(p,5)*circ(p),{3,5}),'12':((37,36,5,9,484),f12,{11})}
for k,(a,f,ex) in cases.items():
    bad=[];b1=[]
    for p in primerange(3,900):
        if p in ex: continue
        s,s1=sums(p,*a)
        if (s-f(p))%(p*p): bad.append(p)
        if k in('09','10') and p%4==3 and s1%p: b1.append(p)
        if k=='07' and L(-6,p)==1 and (144*s1+43*s-6*p*L(-1,p))%(p*p): b1.append(p)
    print(k,'fail',bad,'second part fail',b1,flush=True)
bad=[]
for p in primerange(5,900):
    if p%4==3:
        s,s1=sums(p,3,2,4,-2,-288)
        if s%p or s1%p: bad.append(p)
print('13',bad)
def integ(b,c,B,C,m,al,be,mul,N):
    t=[1,b];u=[1,B]
    for n in range(1,2*N):
        t.append(((2*n+1)*b*t[n]-n*(b*b-4*c)*t[n-1])//(n+1)); u.append(((2*n+1)*B*u[n]-n*(B*B-4*C)*u[n-1])//(n+1))
    s=0;bad=[]
    for n in range(1,N):
        k=n-1; s=s*m+(al*k+be)*comb(2*k,k)*t[k]*u[2*k]
        q,r=divmod(s,mul*n*comb(2*n-1,n-1))
        if r or q%2==0: bad.append(n)
    return bad[:10]
print('11(i)',integ(31,-32,7,1,2700,76,35,3,700),'12(i)',integ(37,36,5,9,484,96,25,1,700))
