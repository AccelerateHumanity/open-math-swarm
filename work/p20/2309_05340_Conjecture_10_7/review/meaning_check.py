# From-definition check over Z[q]/p-samples: build H_q(S_n) from reduced words, t_l from the cycles
# (one-line notation), both permutation-multiplication conventions; verify Conj 10.7 as printed.
import itertools
from math import ceil
def run(n,q,right):
    S=list(itertools.permutations(range(1,n+1)))
    comp=lambda u,v: tuple(u[v[x]-1] for x in range(n))
    mul=(lambda u,v: comp(v,u)) if right else comp   # 'right': Mathas-style right action
    inv=lambda w: sum(w[a]>w[b] for a in range(n) for b in range(a+1,n))
    ident=tuple(range(1,n+1)); L={w:inv(w) for w in S}
    s=[]
    for a in range(1,n):
        w=list(ident); w[a-1],w[a]=w[a],w[a-1]; s.append(tuple(w))
    def Ls(a,x): # T_s * x
        r={}
        for w,c in x.items():
            sw=mul(a,w)
            if L[sw]>L[w]: r[sw]=r.get(sw,0)+c
            else:
                r[sw]=r.get(sw,0)+q*c; r[w]=r.get(w,0)+(q-1)*c
        return {w:c for w,c in r.items() if c}
    def word(w):
        r=[]
        while w!=ident:
            for a in s:
                if L[mul(a,w)]<L[w]: r.append(a); w=mul(a,w); break
        return r
    W={w:word(w) for w in S}
    def M(x,y):
        r={}
        for w,c in x.items():
            z=y
            for a in reversed(W[w]): z=Ls(a,z)
            for v,d in z.items(): r[v]=r.get(v,0)+c*d
        return {w:c for w,c in r.items() if c}
    def cyc(l,w): return tuple(x if x<l or x>w else (l if x==w else x+1) for x in range(1,n+1))
    # additive-length rule and quadratic rule
    if n<=4:
        for u in S:
            for v in S:
                if L[mul(u,v)]==L[u]+L[v]: assert M({u:1},{v:1})=={mul(u,v):1}
    t=[None]+[{cyc(l,w):1 for w in range(l,n+1)} for l in range(1,n+1)]
    def sub(x,y):
        r=dict(x)
        for w,c in y.items(): r[w]=r.get(w,0)-c
        return {w:c for w,c in r.items() if c}
    for i in range(1,n):   # the paper's (75), which pins down the normalisation of q;
        # with the opposite multiplication of permutations its left side is q t_i t_{i+1}
        a=M(t[i],t[i+1]) if right else M(t[i+1],t[i]); lhs={w:q*c for w,c in a.items() if q*c}
        assert lhs==sub(M(t[i],t[i]),t[i])
    for i in range(1,n+1):
        for j in range(1,n+1):
            C=sub(M(t[i],t[j]),M(t[j],t[i])); p=C; m=1
            if i==j: assert not C
            while p: p=M(p,C); m+=1
            assert m<=ceil((n-j)/2)+1 and (i>j or m<=j-i+1),(n,q,i,j,m)
for n in range(1,6):
    for q in (0,1,2,-1,3): 
        for r in (False,True): run(n,q,r)
    print(n,"ok",flush=True)
