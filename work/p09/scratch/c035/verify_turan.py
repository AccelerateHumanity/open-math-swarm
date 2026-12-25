# Explicit check: pattern on 4 classes (class 1 recursive). weights w = k + f, k=1, t=7: every 4-set must have weight sum <= 6.
import itertools as I, random
f={'000': -1, '001': 1, '002': -1, '003': -1, '012': 1, '013': 1, '022': -1, '023': -1, '033': -1, '122': 1, '123': 1, '133': 1, '222': -1, '223': -1, '233': -1, '333': -1}
x=[0.0021, 0.5486, 0.3711, 0.0783]
def F(t): return f.get(''.join(sorted(t)),0)
# vertex labels: tuple path of classes; recursion into class 1
def build(n,depth):
    V=[]
    def rec(prefix,n,d):
        if d==0 or n<4:
            for i in range(n): V.append(prefix+('0',))  # leftover: class 0 terminal -> treat as class '0' at this level (any valid assignment)
            return
        sizes=[round(n*a) for a in x]; sizes[1]=n-sum(sizes)+sizes[1]
        for c in '023':
            for i in range(sizes[int(c)]): V.append(prefix+(c,))
        rec(prefix+('1',),sizes[1],d-1)
    rec((),n,depth); return V
def w(a,b,c):
    # find level of first divergence
    L=0
    while L<len(a)-1 and a[L]==b[L]==c[L]: L+=1
    if not(a[L]==b[L]==c[L]) or len(a)==len(b)==len(c): pass
    return 1+F((a[L],b[L],c[L]))
def check(V):
    bad=0
    for q in I.combinations(range(len(V)),4):
        s=sum(w(*[V[i] for i in tr]) for tr in I.combinations(q,3))
        if s>6: bad+=1; return q,s
    return None
# a terminal level with all class '0' vertices: f(000)=-1 so all weights 0 -> fine; check generic small configs exhaustively
# exhaustive over class-paths of length<=3 multiset of 4 vertices
import itertools
labels=[p+(c,) for p in [(),('1',),('1','1')] for c in '0123' if not (c=='1' and len(p)<2)]
labels=[l for l in labels]
labels=[('0',),('2',),('3',),('1','0'),('1','2'),('1','3'),('1','1','0'),('1','1','2'),('1','1','3'),('1','1','1','0')]
worst=0
for q in I.combinations_with_replacement(labels,4):
    if any(q.count(l)>1 for l in q): pass
    s=sum(w(*tr) for tr in I.combinations(q,3)); worst=max(worst,s)
    if s>6: print('VIOLATION',q,s)
print('max 4-set weight',worst)
# density
tot=0
for a,b,c in I.product(range(4),repeat=3):
    if a==b==c==1: continue
    tot+=x[a]*x[b]*x[c]*(1+F((str(a),str(b),str(c))))
print('density (k=1, t=7):', tot/(1-x[1]**3), ' conj value 1+pi(K4^-) <= 1.2865')
# explicit finite graph check
V=build(45,4)
print('n',len(V),'violation:',check(V))
tot=0;n=len(V)
for t in I.combinations(range(n),3): tot+=w(*[V[i] for i in t])
from math import comb
print('finite weight/C(n,3)=',tot/comb(n,3))
