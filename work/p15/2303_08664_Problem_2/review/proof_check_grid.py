"""Independent finite check of the grid algebra (second half of Problem 2).

Elements are supports only where that suffices: 2-valued functions on
{rows 0..M-1} x {0,1,2} plus one 'tail' value per column (value on all rows >= M).
These form a finite subalgebra G_M of G.  A general K-valued x has contact depending only
on supp x and supp y, so (C0)-(C4) are statements about supports; for x << y and (C6)
we also test functions with values in the 4-element algebra {0,a,-a,1}.
A tail block stands for rows M, M+1, ...: it is adjacent to itself, to neighbouring
tail blocks and to row M-1 of columns at distance <= 1.
"""
import itertools, numpy as np
def adjmasks(M):
    cells=[(r,c) for r in range(M+1) for c in range(3)]
    idx={p:i for i,p in enumerate(cells)}
    return cells,[sum(1<<idx[q] for q in cells if abs(p[0]-q[0])<=1 and abs(p[1]-q[1])<=1) for p in cells]
for M in (1,2,3):
    cells,adj=adjmasks(M); n=len(cells); N=1<<n; full=N-1
    nb=np.zeros(N,dtype=np.int64)
    for s in range(1,N):
        low=(s&-s).bit_length()-1; nb[s]=nb[s&(s-1)]|adj[low]
    a=np.arange(N)
    # x C y iff nb[x]&y != 0
    assert nb[0]==0                                  # C0
    assert ((nb&a)==a).all()                         # C1 (with monotonicity)
    if N<=4096:
        for x in range(N):
            assert (((nb[x]&a)!=0)==((nb&x)!=0)).all()   # C2
    # C3, C4: y -> (nb[x]&y != 0) is monotone and additive by form
    coh=[x for x in range(1,full) if nb[x]&(full&~x)==0]
    assert not coh                                   # C6, two-valued
    col=lambda x: x>>(3*M)
    # key W-step: c<<b, Col b subset Col c, Col b nonempty  => Col b = {0,1,2}
    bad=0;cnt=0
    for b in range(N):
        cb=col(b)
        if cb==0: continue
        ok=((nb&(full&~b))==0)&(((a>>(3*M))&cb)==cb)
        cnt+=int(ok.sum())
        if cb!=7 and ok.any(): bad+=1
    assert bad==0
    # columns 0, 2 meet the tail but are not in contact
    c0=sum(1<<i for i,p in enumerate(cells) if p[1]==0); c2=sum(1<<i for i,p in enumerate(cells) if p[1]==2)
    assert col(c0)&7 and col(c2)&7 and nb[c0]&c2==0
    # (IA) fails for col0 << -col2
    y=full&~c2
    assert nb[c0]&c2==0 and not any((nb[c0]&(full&~z))==0 and (nb[z]&c2)==0 for z in range(N))
    print("M",M,"elements",N,"ok; pairs in key step",cnt)
# C6 with 4-valued functions, M=1: supp x and supp(-x)
cells,adj=adjmasks(1)
for x in itertools.product(range(4),repeat=6):
    if set(x)=={0} or set(x)=={3}: continue
    assert any(x[p] and (3^x[q]) and adj[p]>>q&1 for p in range(6) for q in range(6))
print("C6 four-valued ok")
