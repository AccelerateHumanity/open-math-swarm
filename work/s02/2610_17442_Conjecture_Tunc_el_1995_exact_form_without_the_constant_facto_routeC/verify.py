# numerical check with the true parameters (Taylor arithmetic in mpmath, no finite differences)
from mpmath import mp,mpf,sqrt,log
import random
mp.dps=60
eps=mpf(1)/10**4; Lam=mpf(100)**(10**4); R=mpf(10)**(25000); M=400; N=36000
def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(4)]
def add(*v): return [sum(c) for c in zip(*v)]
def sc(c,a): return [c*x for x in a]
def pw(q,e):  # q^e
    d=[x/q[0] for x in q]; r=[mpf(1),0,0,0]
    for k in range(1,4): r[k]=sum((e*j-(k-j))*d[j]*r[k-j] for j in range(1,k+1))/k
    return sc(q[0]**e,r)
def lg(q):
    d=[x/q[0] for x in q]; r=[log(q[0]),0,0,0]
    for k in range(1,4): r[k]=d[k]-sum(j*r[j]*d[k-j] for j in range(1,k))/k
    return r
one=[mpf(1),0,0,0]
def psi(u,t):
    def term(c1,c2,t,L):
        u2,t2=mul(u,u),mul(t,t)
        return mul(mul(u,add(sc(c1,u2),sc(c2,t2))),pw(add(one,sc(L,add(u2,t2))),-eps))
    h=mpf(1)/2
    return add(term(-mpf(1)/6,h,t,1),term(mpf(1)/3,-h,add(t,sc(-1,one)),Lam),term(mpf(1)/3,-h,add(t,one),Lam))
def f(u,t):
    b=add(lg(add(one,sc(-1/R**2,mul(u,u)))),lg(add(one,sc(-1/R**2,mul(t,t)))))
    return add(sc(-M,b),sc(N/R**3,psi(u,t)))
def ratio(g): return abs(6*g[3])/(2*(2*g[2])**mpf(1.5)) if g[2]>0 else 'NONCONVEX'
S=[mpf(1),mpf(0),mpf(0),mpf(0)]
g=f([0,mpf(1),0,0],pw([mpf(1),0,mpf(1),0],mpf(1)/2)); print("F ratio at X=diag(1,-1), H=[[1,1],[1,1]]:",mp.nstr(ratio(g),10))
g=psi([0,mpf(1),0,0],pw([mpf(1),0,mpf(1),0],mpf(1)/2)); print("D3 Psi:",mp.nstr(6*g[3],10))
random.seed(1); best=0;bs=0
for it in range(60000):
    th=mpf(random.uniform(0,6.2832)); a,b=mp.cos(th),mp.sin(th)
    c=random.choice([0,1,1,-1]); e=random.choice([random.uniform(-2,2),random.uniform(-10100,100),random.uniform(0,25000),25000])
    if e==25000: u,t=R*(1-mpf(10)**random.uniform(-6,0)),R*random.choice([1,-1])*(1-mpf(10)**random.uniform(-6,0)); 
    else:
        r=min(mpf(10)**e,R*mpf('.7'));al=random.uniform(0,6.2832);u,t=r*mp.cos(al),c+r*mp.sin(al)
    if e==25000 and random.random()<.5: a,b=(1-abs(u)/R)*a,(1-abs(t)/R)*b
    v=ratio(f([u,a,0,0],[t,b,0,0])); w=abs(6*psi([u,a,0,0],[t,b,0,0])[3])/sqrt(a*a+b*b)**3
    if v=='NONCONVEX': print(v,u,t);break
    best=max(best,v);bs=max(bs,w)
print("max f ratio over samples",mp.nstr(best,10)," max |D3psi|/|h|^3",mp.nstr(bs,10))
