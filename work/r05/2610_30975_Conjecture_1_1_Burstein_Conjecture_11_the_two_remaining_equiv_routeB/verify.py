"""Checks (1) four generating-tree models against brute force for every S; (2) every identity of the proof,
coefficient by coefficient in noncommuting letters, for words up to a given length."""
import sys
from functools import lru_cache
from itertools import product, permutations, combinations
from collections import Counter
T,F=1,0
def cut(l):
    l=list(l)
    while l and not l[-1]: l.pop()
    return tuple(l)
def keep(t):
    n=0
    for b in t:
        n+=1
        if b: break
    return n
def op3124(s,j,e): return cut(s[:j+1])+(F,)*(len(s)-1-j+e)
def op3241(s,j,e): return s[:j]+(T,)+(F,)*(e+(len(s)-1-j if s[j] else 0))
def op2431(s,j,e): return s[:j]+(T,)+(F,)*(e+keep(s[j+1:]))
@lru_cache(None)
def G3124(s,w):   # all letters x,y,X
    if not w: return 1
    if w[0]=='X': return G3124(s+(T,),w[1:])
    return sum(G3124(op3124(s,j,w[0]=='x'),w[1:]) for j in range(len(s)))
@lru_cache(None)
def G2314(s,w):   # s: list l(h) (1-based) of leftmost gap cut-related to h
    if not w: return 1
    if w[0]=='X': return G2314(s+(1,),w[1:])
    m=len(s);r=0
    for j in range(1,m+1):
        a=sum(1 for h in range(j+1,m+1) if s[h-1]<=j)
        r+=G2314(s[:j]+(j+1,)*(a+(w[0]=='x')),w[1:])
    return r
@lru_cache(None)
def Gs(which,s,w):
    if not w: return 1
    o=op3241 if which=='3241' else op2431
    return sum(Gs(which,o(s,j,w[0]=='x'),w[1:]) for j in range(len(s)))
def avoids(p,pat):
    for c in combinations(p,4):
        if all((c[a]<c[b])==(pat[a]<pat[b]) for a in range(4) for b in range(a)): return False
    return True
def destops(n,pat):
    C=Counter()
    for p in permutations(range(1,n+1)):
        if avoids(p,pat): C[frozenset(p[i] for i in range(n-1) if p[i]>p[i+1])]+=1
    return C
def endwords(S,n,op):  # words for (A): X = insertion at the open right end
    if n==0: yield ();return
    for w in endwords(S,n-1,op): yield (('x' if n in S else 'y'),)+w
    if op:
        for w in endwords(S,n-1,n in S): yield ('X',)+w
nb=int(sys.argv[1]);L=int(sys.argv[2])
for n in range(1,nb+1):
    d={p:destops(n,tuple(map(int,p))) for p in ('2314','3124','2431','3241')}
    ok=True
    for b in range(2**n):
        S=frozenset(i+1 for i in range(n) if b>>i&1)
        for p in d:
            c=sum(v for k,v in d[p].items() if k<=S)
            if p in('2431','3241'): m=Gs(p,(T,),tuple('x' if i in S else 'y' for i in range(n,0,-1)))
            else: m=sum((G2314 if p=='2314' else G3124)((),w) for w in endwords(S,n,True))
            ok&=(c==m)
    print('n',n,'models==brute',ok,'2314~3124',d['2314']==d['3124'],'2431~3241',d['2431']==d['3241'],flush=True)
# --- series: dict word->int truncated at length L
def words(l,al): return product(al,repeat=l)
def ser(f,al): return {w:v for l in range(L+1) for w in words(l,al) if (v:=f(w))}
def add(*a):
    r=Counter()
    for c,s in a:
        for w,v in s.items(): r[w]+=c*v
    return {w:v for w,v in r.items() if v}
def mul(a,b):
    r=Counter()
    for u,p in a.items():
        for v,q in b.items():
            if len(u)+len(v)<=L: r[u+v]+=p*q
    return {w:v for w,v in r.items() if v}
one={():1}
def inv(a):
    n=add((1,one),(-1,a)); r=one
    for _ in range(L): r=add((1,one),(1,mul(n,r)))
    return r
def trunc(a,l): return {w:v for w,v in a.items() if len(w)<=l}
let=lambda c:{(c,):1}
x,y,X=let('x'),let('y'),let('X')
# (B)
K=ser(lambda w:Gs('3241',(T,),w),'xy'); Ki=inv(K)
f=[ser(lambda w:Gs('3241',(T,)*(a+1),w),'xy') for a in range(6)]
g=[ser(lambda w:Gs('2431',(T,)+(F,)*a,w),'xy') for a in range(6)]
print('(B) path values = run values',f==g)
print('(B) equation',all(f[a]==add((1,one),*[(1,mul(add((1,mul(x,f[a+1-p])),(1,mul(y,f[a-p]))),mul(Ki,f[p]))) for p in range(a+1)]) for a in range(5)))
# (A)
K=ser(lambda w:G3124((),w),'xyX')
print('(A) K equal',K==ser(lambda w:G2314((),w),'xyX'))
W1=ser(lambda w:G3124((T,),w),'xyX'); D=mul(W1,inv(K))
W=[ser(lambda w:G3124((T,)*m,w),'xyX') for m in range(5)]
N=[D]+[mul(add((1,W[m+1]),(-1,W[m])),inv(K)) for m in range(1,4)]
print('(A) part r value = D^r K',ser(lambda w:G3124((T,F,F),w),'xyX')==mul(D,mul(D,mul(D,K))))
for n in range(3):
    r=add((1,one) if n==0 else (0,one),(1,mul(y,N[n])),(1,mul(X,N[n+1])),*[(1,mul(x,mul(N[i],N[j]))) for i in range(n+1) for j in range(n+1-i)],*[(1,mul(y,mul(N[i],N[j]))) for i in range(n) for j in range(n-i)])
    print('(A) equation N',n,N[n]==r)
