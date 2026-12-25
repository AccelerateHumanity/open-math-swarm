# Reviewer's check of the proof. H_q(S_n) in the left regular representation, from T_s T_w rules.
# Part 1: exact over Z[q] (hence every commutative ring and every q), by substituting q = 2^400:
#   coefficients of all polynomials below are < 2^399, so vanishing at 2^400 means vanishing.
# Part 2: Lemma D (iii),(iv), Lemma E on ALL of K, by linear algebra mod p.
import itertools, random, numpy as np
from math import ceil
class Hecke:
    def __init__(s,n,q):
        s.n,s.q=n,q; s.S=list(itertools.permutations(range(n)))
        s.inv={w:sum(w[a]>w[b] for a in range(n) for b in range(a+1,n)) for w in s.S}
        s.one={tuple(range(n)):1}
    def sw(s,i,w): return tuple(i+1 if x==i else i if x==i+1 else x for x in w)
    def T(s,i,v):                      # i = 0..n-2 ; T_i * v
        r={}
        for w,c in v.items():
            u=s.sw(i,w)
            if s.inv[u]>s.inv[w]: r[u]=r.get(u,0)+c
            else: r[u]=r.get(u,0)+s.q*c; r[w]=r.get(w,0)+(s.q-1)*c
        return {w:c for w,c in r.items() if c}
    def Tw(s,w,v):                     # T_w * v via a reduced word
        word=[]
        while s.inv[w]:
            i=next(i for i in range(s.n-1) if s.inv[s.sw(i,w)]<s.inv[w]); word.append(i); w=s.sw(i,w)
        for i in reversed(word): v=s.T(i,v)
        return v
    def lin(s,*ts):
        r={}
        for a,v in ts:
            for w,c in v.items(): r[w]=r.get(w,0)+a*c
        return {w:c for w,c in r.items() if c}
    def cyc(s,l,w): return tuple(x if x<l or x>w else (l if x==w else x+1) for x in range(s.n))
    def t(s,l,v): return s.lin(*[(1,s.Tw(s.cyc(l,w),v)) for w in range(l,s.n)])   # definition
    def C(s,i,j,v): return s.lin((1,s.t(i,s.t(j,v))),(-1,s.t(j,s.t(i,v))))
def exact(n):
    q=1<<400; A=Hecke(n,q); T,t,C,lin,o=A.T,A.t,A.C,A.lin,A.one
    for i in range(n-1):
        assert t(i,o)==lin((1,o),(1,T(i,t(i+1,o))))
        z=t(i+1,t(i,o)); assert T(i,z)==lin((q,z)); assert lin((q,z))==lin((1,t(i,t(i,o))),(-1,t(i,o)))   # A, (75)
        if i+2<n:
            z=t(i+2,t(i+1,o)); y=T(i,z); assert C(i,i+1,o)==lin((q,y),(-1,T(i+1,y)))      # B
            b=t(i+1,C(i,i+1,o)); assert T(i,b)==lin((q,b))                              # D(ii)
        for j in range(i+1,n):
            v=C(j-1,j,o)
            for a in reversed(range(i,j-1)): v=T(a,v)
            assert v==C(i,j,o)                                                       # C
    least={}
    for i in range(n):
        for j in range(n):
            v=o; m=0
            while v: v=C(i,j,v); m+=1
            b=ceil((n-1-j)/2)+1
            assert m<=b and (i>j or m<=j-i+1); least[i+1,j+1]=m
            if i<j: assert m==min(b,j-i+1)
    print("exact Z[q], n =",n,"ok",flush=True)
def nullspace(M,p):
    M=M.copy()%p; r=0; piv=[]
    for c in range(M.shape[1]):
        k=np.nonzero(M[r:,c])[0]
        if not len(k): continue
        k=r+k[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        f=M[:,c].copy(); f[r]=0; M=(M-np.outer(f,M[r]))%p; piv.append(c); r+=1
        if r==M.shape[0]: break
    free=[c for c in range(M.shape[1]) if c not in piv]; N=np.zeros((M.shape[1],len(free)),dtype=np.int64)
    for a,c in enumerate(free):
        N[c,a]=1
        for b,pc in enumerate(piv): N[pc,a]=-M[b,c]%p
    return N
def rank(M,p): return M.shape[1]-nullspace(M,p).shape[1]
def modp(n,q,p):
    A=Hecke(n,q); ix={w:a for a,w in enumerate(A.S)}; N=len(A.S); I=np.eye(N,dtype=np.int64)
    def mat(f):
        M=np.zeros((N,N),dtype=np.int64)
        for w in A.S:
            for u,c in f({w:1}).items(): M[ix[u],ix[w]]=c%p
        return M
    T=[mat(lambda v:A.T(i,v)) for i in range(n-1)]; t=[mat(lambda v:A.t(i,v)) for i in range(n)]
    mm=lambda *X: __import__('functools').reduce(lambda a,b:a@b%p,X)
    com=lambda a,b:(mm(a,b)-mm(b,a))%p
    P=lambda a,b: mm(I,*T[a:b])
    dims=[]
    for J in range(n-2):
        j=J+1; K=nullspace(mm((T[J]-q*I)%p,t[j]),p); dims.append((K.shape[1],rank(t[J],p))); Cc=com(t[J],t[j])
        assert not mm(Cc,K).any()
        if J>=1:
            s=T[J-1]; assert (mm(s,Cc,s,K)==mm(t[J],(q*I-T[J])%p,s,t[j],K)).all()
        for i in range(J+1):
            B=com(t[i],t[j]); assert not mm(B,K).any()
            for m in range(J):
                X=mm(B,P(m,J),K); Y=mm(P(max(i,m+1),J),K)  # Lemma E (i<=m) and the Remark (i>m)
                assert rank(np.hstack([Y,X]),p)==rank(Y,p)
    print("mod",p,"n =",n,"q =",q,"ok; (dim K, dim t_J H) per J:",dims,flush=True)
for n in range(1,7): exact(n)
for p,qs in ((10007,(0,1,-1,1234)),(2,(0,1)),(3,(0,1,2))):
    for q in qs:
        for n in (3,4,5): modp(n,q,p)
