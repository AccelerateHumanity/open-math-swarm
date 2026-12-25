# exact check of the m=3 argument (all quantities rational)
from fractions import Fraction as F
from math import factorial as f, comb
from collections import defaultdict
P=[(1,1,-1),(1,-1,1),(-1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def walk(n):
    d={(0,0,0):1}
    for _ in range(n):
        e=defaultdict(int)
        for (a,b,c),v in d.items():
            for x,y,z in P:e[a+x,b+y,c+z]+=v
        d=e
    return d
def C(d,n): return 1-F(2*sum(v for k,v in d.items() if min(k)>0),6**n)
def tail(K,t): # P(sum of K signs >= t), K even
    return F(sum(comb(K,i) for i in range(K+1) if 2*i-K>=t),2**K)
for N in range(3,18,2):
    d=walk(N)
    delta=C(walk(N-1),N-1)-C(walk(N+1),N+1)
    # one margin 1, other two >=3 : contributes 1/(2N) each
    one=F(sum(v for k,v in d.items() if min(k)>0 and sum(c==1 for c in k)==1),6**N)
    # two margins 1, third >=3 : contributes 1/6 - j/N
    two=0;tw=0
    for j in range((N-1)//2+1):
        k=(N-1)//2-j
        w=F(f(N)*4**k,f(j)*f(j+1)*f(k)**2*6**N)*tail(2*k,4)
        two+=3*w*(F(1,6)-F(j,N)); tw+=3*w
    assert tw==F(sum(v for k,v in d.items() if min(k)>0 and sum(c==1 for c in k)==2),6**N)
    assert delta==2*(one/(2*N)+two)
    print(N,float(delta),float(2*one/(2*N)),float(2*two))
