# signed permutations in standard labelling: s_0 = sign of position 1, s_i swaps positions i,i+1
# (s_i here is s_{n-i} of arXiv:2606.12129)
from itertools import permutations, product, combinations
def length(w):
    n=len(w); return sum(w[i]>w[j] for i in range(n) for j in range(i+1,n))+sum(w[i]+w[j]<0 for i in range(n) for j in range(i,n))
def refl(n):
    return [('+',p,q) for p in range(n) for q in range(p+1,n)]+[('-',p,q) for p in range(n) for q in range(p+1,n)]+[('s',p,p) for p in range(n)]
def act(w,r):
    k,p,q=r; w=list(w)
    if k=='s': w[p]=-w[p]
    elif k=='+': w[p],w[q]=w[q],w[p]
    else: w[p],w[q]=-w[q],-w[p]
    return tuple(w)
def simple(n,i): return ('s',0,0) if i==0 else ('+',i-1,i)
def left(w,i): # s_i * w, acts on values
    f=(lambda v:-v if abs(v)==1 else v) if i==0 else (lambda v:(1 if v>0 else -1)*({i:i+1,i+1:i}.get(abs(v),abs(v))))
    return tuple(f(v) for v in w)
def group(n): return [tuple(a*b for a,b in zip(p,s)) for p in permutations(range(1,n+1)) for s in product((1,-1),repeat=n)]
def cls(w,m): return tuple(0 if abs(v)<=m else (1 if v>0 else -1) for v in w)
def std(c,m): # minimal representative of class word c
    neg=[i for i,x in enumerate(c) if x<0]; w=[0]*len(c); z=1; v=m+1
    for i in reversed(neg): w[i]=-v; v+=1
    for i,x in enumerate(c):
        if x==0: w[i]=z; z+=1
        elif x>0: w[i]=v; v+=1
    return tuple(w)
def quotient(n,m): return [c for c in product((-1,0,1),repeat=n) if c.count(0)==m]
def covers(elts,n):
    S=set(elts); L={w:length(w) for w in elts}; R=refl(n); simp={simple(n,i) for i in range(n)}
    up={w:{} for w in elts}
    for w in elts:
        for r in R:
            v=act(w,r)
            if v in S and L[v]==L[w]+1: up[w][v]=(r in simp)
    return up,L
def is_distributive(elts,E,L):
    # E: dict w -> list of upper covers. checks the order is a distributive lattice graded by L (Birkhoff)
    lo={w:[] for w in elts}
    for w in elts:
        for v in E[w]: lo[v].append(w)
    order=sorted(elts,key=lambda w:L[w]); ji=[w for w in order if len(lo[w])==1]
    N=L[order[-1]]
    if len(ji)!=N: return False
    idx={w:i for i,w in enumerate(ji)}; F={}
    for w in order:
        s=0
        for u in lo[w]: s|=F[u]
        if w in idx: s|=1<<idx[w]
        F[w]=s
        if bin(s).count('1')!=L[w]: return False
    if len(set(F.values()))!=len(elts): return False
    vals=set(F.values())
    # closed under union/intersection  => ring of sets; order = inclusion of F?
    if len(elts)<=400:
        for a in vals:
            for b in vals:
                if a|b not in vals or a&b not in vals: return False
    # covers of inclusion must be exactly E
    inv={F[w]:w for w in elts}
    for w in elts:
        ups={inv[F[w]|1<<i] for i in range(N) if not F[w]>>i&1 and (F[w]|1<<i) in inv}
        if ups!=set(E[w]): return False
    return True
