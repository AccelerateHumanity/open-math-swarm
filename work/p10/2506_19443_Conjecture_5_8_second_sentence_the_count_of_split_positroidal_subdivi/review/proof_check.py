"""Independent exact check for the PROOF review.
(1) Splits WITHOUT using the classification: all hyperplanes spanned by n-1 vertices (via random-free full
    enumeration of vertex subsets) that cut no edge |I\\J|=1 and have vertices strictly on both sides.
    Compare with the list {x(A)=mu : 1<=mu<=k-1, |A|>=mu+1, |A^c|>=k-mu+1}.
(2) Positives: exact determinants of the truncated Vandermonde matrices of the proof.
(3) Negatives: violated three-term Pluecker sign pattern (exact combinatorial certificate)."""
from itertools import combinations
from fractions import Fraction as F
from math import gcd
def nullvec(rows, n):
    """row space rank n-1 -> primitive integer kernel vector, else None"""
    M=[list(r) for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                a,b=M[r][c],M[i][c]; M[i]=[a*x-b*y for x,y in zip(M[i],M[r])]
                g=0
                for x in M[i]: g=gcd(g,x)
                if g>1: M[i]=[x//g for x in M[i]]
        piv.append(c); r+=1
    if r!=n-1: return None
    f=next(c for c in range(n) if c not in piv); L=1
    for i in range(r): L=L*abs(M[i][piv[i]])//gcd(L,M[i][piv[i]])
    v=[0]*n; v[f]=L
    for i in range(r): v[piv[i]]=-M[i][f]*L//M[i][piv[i]]
    return v
def splits(k,n):
    subs=[frozenset(c) for c in combinations(range(n),k)]
    vec=[[1 if i in I else 0 for i in range(n)] for I in subs]
    edges=[(i,j) for i,j in combinations(range(len(subs)),2) if len(subs[i]-subs[j])==1]
    seen=set(); out=set()
    # sum x = k is homogeneous-izable: affine hyperplanes of the slice <-> linear hyperplanes of R^n
    for T in combinations(range(len(subs)),n-1):
        v=nullvec([vec[t] for t in T],n)
        if v is None: continue
        g=0
        for x in v: g=gcd(g,x)
        v=tuple(x//g for x in v)
        if next(x for x in v if x)<0: v=tuple(-x for x in v)
        if v in seen: continue
        seen.add(v)
        s=[sum(v[i] for i in I) for I in subs]
        if min(s)<0<max(s) and all(s[a]*s[b]>=0 for a,b in edges):
            P=frozenset(subs[i] for i in range(len(subs)) if s[i]<=0)
            Q=frozenset(subs[i] for i in range(len(subs)) if s[i]>=0)
            out.add(frozenset((P,Q)))
    return out
def good(k,n):
    subs=[frozenset(c) for c in combinations(range(n),k)]
    for m in range(1,k):
        for a in range(m+1,n-(k-m+1)+1):
            for A in combinations(range(1,n),a):
                A=frozenset(A)
                yield A,m,frozenset(I for I in subs if len(I&A)<=m),frozenset(I for I in subs if len(I&A)>=m)
def det(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            q=M[i][c]/M[c][c]
            if q: M[i]=[x-q*y for x,y in zip(M[i],M[c])]
    return d
def realised(k,n,A,m,M,B):
    a=min(A)
    for e in (1,2,4,8,16,32):
        dl=F(1,2**e); x=[F(2*(i-a)+1,2) for i in range(n)]
        V=[[((dl*dl*x[i])**r if r<M else F(0)) if i in A else (x[i]**r if r>=m else F(0)) for i in range(n)] for r in range(k)]
        ok=True
        for I in combinations(range(n),k):
            d=det([[V[r][i] for i in I] for r in range(k)])
            if (frozenset(I) in B and d<=0) or (frozenset(I) not in B and d!=0): ok=False;break
        if ok: return True
    return False
def obstructed(k,n,B):
    for S in combinations(range(n),k-2):
        S=frozenset(S)
        for x,y,z,w in combinations([i for i in range(n) if i not in S],4):
            p=lambda *u: (S|set(u)) in B
            if (p(x,y) and p(z,w) or p(y,z) and p(x,w)) and not (p(x,z) and p(y,w)): return True
    return False
if __name__=="__main__":
    for k,n in [(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5),(4,6)]:
        s=splits(k,n); g=[frozenset((P,Q)) for _,_,P,Q in good(k,n)]
        assert len(set(g))==len(g) and s==set(g)
        print("classification",k,n,"all splits",len(s),flush=True)
    for k in range(2,6):
        for n in range(k+1,9):
            c=0
            for A,m,P,Q in good(k,n):
                if max(A)-min(A)+1==len(A):
                    assert realised(k,n,A,0,m,P) and realised(k,n,A,m,k,Q); c+=1
                else: assert obstructed(k,n,P)
            assert 2*c==(k-1)*n*(n-k-1); print("positroidal",k,n,c,flush=True)
