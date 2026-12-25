"""Independent check of the algebra and of a finite exact model of the construction.
Model: K = Q(a), a = 2^(1/7), so K^2 has dimension 14 over Q. Arithmetic is exact in K."""
import random
from fractions import Fraction as Fr
import sympy as sp
# ---------- 1. identities
t,p1,p2,s1,s2,u1,u2,d1,d2,q1,q2,th=sp.symbols('t p1 p2 s1 s2 u1 u2 d1 d2 q1 q2 th')
def D_(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
z=lambda e: sp.simplify(sp.expand(e))==0
x=(t,t**2);p=(p1,p2);s=(s1,s2);u=(u1,u2)
neg=lambda a:(-a[0],-a[1]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1])
y=sub(p,x)
ids={
 'D(-p,-q,-r)=D(p,q,r)':D_(neg(p),neg(s),neg(u))-D_(p,s,u),
 'D(s,-s,x)=-2 s×x':D_(s,neg(s),x)+2*cr(s,x),
 'D(x,-x,s)=-2 x×s':D_(x,neg(x),s)+2*cr(x,s),
 'D(s,u,x) quadratic':D_(s,u,x)-((u1-s1)*t**2-(u2-s2)*t-(u1-s1)*s2+(u2-s2)*s1),
 'D(s,u,p-x) quadratic':D_(s,u,y)+((u1-s1)*t**2-(u2-s2)*t-(u1-s1)*(p2-s2)+(u2-s2)*(p1-s1)),
 'D(s,x,p-x)':D_(s,x,y)-(-(p1-2*s1)*t**2+(p2-2*s2)*t-(s1*p2-s2*p1)),
 'D(s,-x,p-x)':D_(s,neg(x),y)+(-p1*t**2+p2*t+(s1*p2-s2*p1)),
 'D(x,-x,p-x)':D_(x,neg(x),y)+2*(-p1*t**2+p2*t),
 'D on a line affine in t':D_(s,u,(p1+t*d1,p2+t*d2))-(((u1-s1)*d2-(u2-s2)*d1)*t+D_(s,u,p)),
}
c,S,v=sp.cos(th),sp.sin(th),sp.symbols('v')
rot=lambda P:(c*P[0]-S*P[1],S*P[0]+c*P[1])
on=(s1-c*v)*c-(s2+S*v)*S
ids['On(..)=rot(x).1 - v']=on-(rot(s)[0]-v)
for k,e in ids.items(): assert z(e),k
print('identities ok:',len(ids))
# ---------- 2. exact model
n=7
class E_:
    __slots__='c'
    def __init__(s,c): s.c=tuple(c)
    def __add__(a,b): return E_(i+j for i,j in zip(a.c,b.c))
    def __sub__(a,b): return E_(i-j for i,j in zip(a.c,b.c))
    def __neg__(a): return E_(-i for i in a.c)
    def __mul__(a,b):
        r=[0]*(2*n)
        for i,ai in enumerate(a.c):
            if ai:
                for j,bj in enumerate(b.c): r[i+j]+=ai*bj
        return E_(r[i]+2*r[i+n] for i in range(n))
    def __eq__(a,b): return a.c==b.c
    def __hash__(a): return hash(a.c)
    def zero(a): return not any(a.c)
    def f(a): return sum(float(ci)*2**(i/n) for i,ci in enumerate(a.c))
def rank(vs):
    M=[[Fr(e) for e in v[0].c+v[1].c] for v in vs]; r=0
    for col in range(2*n):
        k=next((i for i in range(r,len(M)) if M[i][col]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]
        for i in range(r+1,len(M)):
            if M[i][col]:
                q=M[i][col]/M[r][col]; M[i]=[a-q*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
inspan=lambda B,v: rank(B+[v])==rank(B)
N=lambda B: B+[neg(b) for b in B]
def good(B):
    if rank(B)<len(B): return False
    M=N(B)
    return all(not D_(M[i],M[j],M[k]).zero() for i in range(len(M)) for j in range(i) for k in range(j))
rnd=random.Random(1); R_=lambda m=2:E_(rnd.randint(-m,m) for _ in range(n))
def onl(P,d,x): return ((x[0]-P[0])*d[1]-(x[1]-P[1])*d[0]).zero()
trials=0
for run in range(6):
    B=[]; lines=[]; spanned=0
    while len(B)<2*n:
        room=2*n-len(B)
        P=(R_(),R_()); d=(R_(),R_())
        if room>=4 and not (d[0].zero() and d[1].zero()):   # line step
            if rnd.random()<.3: P=(E_([0]*n),)*2            # also lines through 0
            while sum(onl(P,d,x) for x in N(B))<2:
                w=R_(); x=(P[0]+w*d[0],P[1]+w*d[1]); trials+=1
                if good(B+[x]): B.append(x)
            lines.append((P,d))
        elif not inspan(B,P):                                # span step
            for _ in range(1000):
                w=R_(3); x=(w,w*w); y=sub(P,x); trials+=1
                if good(B+[x,y]): B+=[x,y]; break
            else: break                                      # no room left for two independent points
            assert inspan(B,P); spanned+=1
        if room==1: break
    assert good(B)
    M=N(B)
    for P,d in lines: assert sum(onl(P,d,x) for x in M)==2
    # selector lemma: choose one of each pair +-b by arbitrary signs -> same rank and same span
    for _ in range(20):
        Sg=[b if rnd.random()<.5 else neg(b) for b in B]
        assert rank(Sg)==len(B)==rank(Sg+B)
    # matching by parallel lines: lower points over the pair of lines P+Rd, -P+Rd
    for P,d in lines:
        A=[x for x in M if onl(P,d,x)]; A2=[x for x in M if onl(neg(P),d,x)]
        h=lambda x:x[0].f()*d[0].f()+x[1].f()*d[1].f()
        assert min(A,key=h)==neg(max(A2,key=h)) and max(A,key=h)==neg(min(A2,key=h))
    print('run',run,'|B| =',len(B),'lines',len(lines),'span steps',spanned)
print('model ok, candidate points tried:',trials)
