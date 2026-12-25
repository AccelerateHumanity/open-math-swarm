"""Involution length over whole finite Coxeter groups (exact integer / golden-ring arithmetic).
Elements are permutations of the root system.  For every w the full set of involution prefixes is
summarised by (max length, set of maximisers), so Conjecture 1.2 is re-checked at the same time."""
import sys
from collections import Counter
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]+a[1]*b[1], a[0]*b[1]+a[1]*b[0]+a[1]*b[1])  # a+b*phi
def cartan(name):
    t,n=name[0],int(name[1:]); C=[[(0,0)]*n for _ in range(n)]
    for i in range(n): C[i][i]=(2,0)
    def e(i,j,x=(-1,0),y=(-1,0)): C[i][j]=x; C[j][i]=y
    if t in 'AB' or name=='F4' or t=='H':
        for i in range(n-1): e(i,i+1)
        if t=='B' : e(n-2,n-1,(-2,0),(-1,0))
        if name=='F4': e(1,2,(-2,0),(-1,0))
        if t=='H': e(0,1,(0,-1),(0,-1))
    elif t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    elif t=='E':
        for i in range(n-2): e(i,i+1)
        e(2,n-1)            # chain 0..n-2, node n-1 attached to node 2
    return C
def run(name):
    C=cartan(name); n=len(C); Z=(0,0)
    simp=[tuple((1,0) if i==j else Z for j in range(n)) for i in range(n)]
    def refl(i,v):
        c=Z
        for j in range(n): c=add(c,mul(v[j],C[j][i]))
        return tuple(add(v[j],(-c[0],-c[1])) if j==i else v[j] for j in range(n))
    roots={v:k for k,v in enumerate(simp)}; L=list(simp)
    for v in L:
        for i in range(n):
            u=refl(i,v)
            if u not in roots: roots[u]=len(L); L.append(u)
    g=[bytes(roots[refl(i,v)] for v in L) for i in range(n)]
    N=len(L); pad=bytes(range(N,256))
    comp=lambda a,b: b.translate(a+pad)   # (a*b)(x)=a[b[x]]
    one=bytes(range(N)); length={one:0}; order=[one]; word={one:()}
    for w in order:
        for i in range(n):
            u=comp(w,g[i])
            if u not in length: length[u]=length[w]+1; word[u]=word[w]+(i,); order.append(u)
    best={one:(0,frozenset())}; il={one:0}; bad=0
    for w in order[1:]:
        if comp(w,w)==one: b=(length[w],frozenset([w]))
        else:
            m=0; S=set()
            for i in range(n):
                u=comp(w,g[i])
                if length[u]<length[w]:
                    k,T=best[u]
                    if k>m: m,S=k,set(T)
                    elif k==m: S|=T
            b=(m,frozenset(S))
        best[w]=b
        if len(b[1])!=1: bad+=1; continue
        a=next(iter(b[1])); il[w]=1+il[comp(a,w)]
    c=Counter(il.values()); M=max(c)
    print(name,'order',len(order),'rank',n,'non-unique',bad,'max involution length',M,'distribution',sorted(c.items()),flush=True)
    if M>n:
        w=min((w for w in il if il[w]>n),key=lambda w:length[w])
        print('   first element above the rank:',word[w],'involution length',il[w])
for nm in sys.argv[1:]: run(nm)
