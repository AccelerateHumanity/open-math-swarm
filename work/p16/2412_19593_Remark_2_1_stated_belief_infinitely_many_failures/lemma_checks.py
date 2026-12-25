"""Numerical sanity checks of the deterministic statements used in the proof."""
import random, math
from itertools import permutations
from fractions import Fraction as Fr
def L(w): return sum(w[i]>w[j] for i in range(len(w)) for j in range(i+1,len(w),2))
def inv(w): return sum(w[i]>w[j] for i in range(len(w)) for j in range(i+1,len(w)))
random.seed(1)
# (1.1) inv <= 5L, sum|w(p)-p| <= 2 inv
r=0
for m in range(2,9):
    for w in permutations(range(m)):
        l,i=L(w),inv(w); assert i<=5*l and sum(abs(w[p]-p) for p in range(m))<=2*i
        if l: r=max(r,i/l)
print("max inv/L for m<=8:",r)
def near(m,s):
    w=list(range(m))
    for _ in range(s):
        i=random.randrange(m-1); j=min(m-1,i+random.randrange(1,6)); w[i],w[j]=w[j],w[i]
    return w
for _ in range(3000):
    w=near(random.randrange(5,40),random.randrange(1,60)); assert inv(w)<=5*L(w)
# exchange of the entries at positions i,i+2 changes L by 0 or 2 (never 1)
s=set()
for w in permutations(range(6)):
    for i in range(4):
        v=list(w); v[i],v[i+2]=v[i+2],v[i]; s.add(abs(L(v)-L(w)))
print("changes of L under exchange of positions i,i+2:",s)
# Section 2: removing aligned pairs of positions keeps the other odd inversions; the best g pairs carry >= (g/m)L
for _ in range(2000):
    m=random.randrange(6,30); w=random.sample(range(m),m); g=random.randrange(1,m//2+1)
    t=[sum((w[min(a,q)]>w[max(a,q)]) for a in (2*i,2*i+1) for q in range(m) if (q-a)%2 and not (a==2*i+1 and q==2*i)) for i in range(m//2)]
    I=sorted(range(m//2),key=lambda i:-t[i])[:g]
    v=[w[p] for p in range(m) if p//2 not in I or p//2>=m//2]
    assert L(v)<=(1-Fr(g,m))*L(w)
# Section 3: insertion bound.  J in increasing order; adds at most 3|r-p0|+2(cross+A') each
for _ in range(1000):
    m=random.randrange(10,40); w=near(m,20); g=random.randrange(1,6); J=sorted(random.sample(range(m),g)); win=random.randrange(1,6)
    cur=[(p,w[p]) for p in range(m) if p not in J]; vals=sorted(x for _,x in cur); rk={x:i for i,x in enumerate(vals)}; cur=[(p,rk[x]) for p,x in cur]
    base=L([x for _,x in cur]); assert base>=0; oldpairs=[(a,b) for a in range(m) for b in range(a+1,m,2) if a not in J and b not in J and w[a]>w[b]]
    tot=0
    for p in J:
        i=sum(q<p for q,_ in cur); lo=max(0,i-win); hi=min(len(cur),i+win); x=random.randint(lo,hi)
        cur=[(q,y+(y>=x)) for q,y in cur]; cur.insert(i,(p,x)); tot+=5*win+2*sum(w[q]>=p for q in range(p))
    v=[x for _,x in cur]; assert sorted(v)==list(range(m)) and L(v)<=len(oldpairs)+tot
# Section 4: exact mean under the density 1+kappa*c_p(2x-1)
for m in range(2,30):
    S=sum(Fr(1,2)-Fr(q-p,3*m) for p in range(1,m+1) for q in range(p+1,m+1,2))
    T=sum(d*(m-d) for d in range(1,m,2)); assert S==Fr(m*m//4,2)-Fr(T,3*m) and T>=Fr(m**3,12)-m
# Section 5: in a parity word with o O's and e E's some letter type has many letters with large imbalance
for _ in range(20000):
    b=random.randrange(16,60); 
    if random.random()<.5: S=[random.random()<random.choice([.2,.5,.8]) for _ in range(b)]
    else:
        S=[]; 
        while len(S)<b: S+= [random.random()<.5]*random.randrange(1,b)
        S=S[:b]
    o=sum(S); e=b-o
    if min(o,e)<b/8: continue
    imbO=[abs(sum(1 for q in range(b) if not S[q] and q>p)-sum(1 for q in range(b) if not S[q] and q<p)) for p in range(b) if S[p]]
    imbE=[abs(sum(1 for q in range(b) if S[q] and q>p)-sum(1 for q in range(b) if S[q] and q<p)) for p in range(b) if not S[p]]
    assert sum(x>=e/4 for x in imbO)>=o/4 or sum(x>=o/2 for x in imbE)>=math.floor(3*e/8)
# Section 7: linear coefficients
for m in range(2,60):
    c=[sum(1 for q in range(p+1,m+1,2))-sum(1 for q in range(p-1,0,-2)) for p in range(1,m+1)]
    assert max(map(abs,c))<=m/2 and (m<20 or m**3/200<=sum(x*x for x in c)/12<=m**3/100)
print("all checks passed")
