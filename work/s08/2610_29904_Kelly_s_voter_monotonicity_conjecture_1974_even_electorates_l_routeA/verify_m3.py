# Exact check (rational arithmetic) of every identity/inequality in writeup.md, m=3.
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import comb
steps=[s for s in product((1,-1),repeat=3) if abs(sum(s))!=3]   # (ab, bc, ca)
sg=lambda v:(v>0)-(v<0)
law={(0,0,0):1}; tot=1; L=[]
def conv(l):
    r=defaultdict(int)
    for (a,b,c),w in l.items():
        for (x,y,z) in steps: r[a+x,b+y,c+z]+=w
    return r
def delta(k):  # P(k iid steps, 0 w.p.5/9, +-1 w.p. 2/9, return to 0)
    d={0:1}
    for _ in range(k):
        r=defaultdict(int)
        for v,w in d.items():
            r[v]+=5*w; r[v+1]+=2*w; r[v-1]+=2*w
        d=r
    return F(d[0],9**k),F(d.get(1,0),9**k)
st={}
KM=13
for n in range(1,2*KM+3):
    law=conv(law); tot*=6
    P=lambda f:F(sum(w*f(*s) for s,w in law.items()),tot)
    if n%2==0:
        Q=P(lambda a,b,c:(a>0 and b>0 and c>0)or(a<0 and b<0 and c<0))
        t=P(lambda a,b,c:a==0);P2=P(lambda a,b,c:a==0==b);T=P(lambda a,b,c:a==b==c==0)
        E=P(lambda a,b,c:sg(a)*sg(b));E3=P(lambda a,b,c:sg(a)*sg(b)*(c==0))
        assert t==F(comb(n,n//2),2**n)
        assert E3==(-t+T)/3                       # Lemma 2
        assert 4*Q==1-2*t+3*P2-2*T+3*E            # Lemma 1
        st[n]=(Q,t,P2,T,E)
    else:
        same=P(lambda a,b,c:abs(a)==1 and a==b)
        st[n]=(same,)
prev=None
for k in range(1,KM+1):
    n=2*k;N=n+1
    Q,t,P2,T,E=st[n];Q_,t_,P2_,T_,E_=st[n+2];same,=st[N]
    dl,d1=delta(k)
    assert dl==P2/t and d1<=dl
    assert t_==t*F(2*k+1,2*k+2) and t-t_==t_/N
    assert same==2*t_*(dl/3+2*d1/3) and same<=2*t_*dl
    R=N*((E+P2)-(E_+P2_))-F(2,3)*t_*dl-same       # = E[A-N/3; same]
    from math import factorial as f
    w=[F(2*f(N),f(a+1)*f(a)*f(k-a)**2)/F(6)**(2*a+1)/F(3)**(2*(k-a)) for a in range(k+1)]
    assert sum(w)==same
    assert R==sum(x*(F(2*a+1)-F(N,3)) for a,x in enumerate(w))   # Lemma 3
    assert sum(x*((k-a)**2-4*a*(a+1)) for a,x in enumerate(w))==0
    assert 3*R<=F(2,k+1)*same
    D=4*(Q_-Q); low=2*t_*(1-dl*(4+F(2,k+1)))/N
    assert T>T_ and D>=low
    assert D>0
    print("n=%d C=%.6f C(n)-C(n+2)=%s ~%.3e delta=%.5f crit=%.4f bound_positive=%s"%(n,1-Q,(Q_-Q) if n<9 else '',float(Q_-Q),dl,float(dl*(4+F(2,k+1))),low>0))
