"""PROOF review. Symbolic + exact checks, transition kernel written from the paper's (4),(6)."""
import sympy as sp, random
from fractions import Fraction as F
a,b,t=sp.symbols('a b t'); r=(1-a)*(1-b)/(a*b)
# (i) factorisation
assert sp.simplify((1-b+b*t)*(1-a+a*t)-(t-a*b*(1-t)*(t-r)))==0
# (ii) one-step generating function, every interval [s,s+m) in level n, symbolically, all patterns
prob={(0,0):sp.Integer(0),(1,0):a,(0,1):b,(1,1):sp.Integer(1)}
def children(v):
    L=[((),sp.Integer(1))]; x=(0,)+v+(0,)
    for j in range(len(v)+1):
        q=prob[x[j],x[j+1]]
        L=[(e+(c,),w*(q if c else 1-q)) for e,w in L for c in (0,1) if (q if c else 1-q)!=0]
    return L
def isint(e): return '1' not in ''.join(map(str,e)).strip('0') or '0' not in ''.join(map(str,e)).strip('0')
k=0
for n in range(8):
    for m in range(n+2):
        for s in range(n+2-m):
            v=(0,)*s+(1,)*m+(0,)*(n+1-s-m); C=children(v)
            assert all(isint(e) for e,_ in C)
            g=sum(w*t**sum(e) for e,w in C)
            want=1 if m==0 else (1-b+b*t)*(1-a+a*t)*t**(m-1)
            assert sp.expand(g-want)==0; k+=1
print("factorisation ok; generating function ok on",k,"interval configurations")
# (iii) the intermediate claims of `core` in exact arithmetic, law of Y_n by the walk from (ii)
random.seed(5); cases=0
while cases<40:
    A,B=F(random.randint(1,20),20),F(random.randint(1,20),20)
    if A+B<=1: continue
    cases+=1; R=(1-A)*(1-B)/(A*B); u,d=A*B,(1-A)*(1-B); law={1:F(1)}; old=F(0)
    T=[R+(1-R)*F(i,5) for i in range(1,5)]
    for n in range(26):
        p=law.get(0,F(0)); H=lambda x: sum(w*x**k for k,w in law.items() if k)
        assert old<=p<=R; old=p
        if R>0: assert p+H(R)==R
        assert p+H(F(1))==1
        for x in T:
            ph=(1-B+B*x)*(1-A+A*x)/x
            assert 0<=ph<1 and p+H(x)<=x and H(x)<=x*ph**n and R-x*ph**n<=p
        new={}
        for k,w in law.items():
            for kk,q in ([(0,F(1))] if k==0 else [(k+1,u),(k,1-u-d),(k-1,d)]):
                if q: new[kk]=new.get(kk,0)+w*q
        law=new
print("steps of core ok:",cases,"pairs, n<=25, 4 values of t each")
