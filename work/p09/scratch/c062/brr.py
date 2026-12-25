# 2608.30002 Conj 9.1: B_k(x) real-rooted, interlacing; exact Sturm via flint
from flint import fmpz_poly as P
import sys
x=P([0,1])
def Bp(k):
    if k==1: return P([1])
    # prefix 1/2-words, k-1 ones, b twos ballot
    pre={(0,0,1):P([1])}
    for a in range(k):
        for b in range(a+1):
            for l in (1,2):
                v=pre.get((a,b,l))
                if v is None: continue
                if a<k-1: pre[a+1,b,1]=pre.get((a+1,b,1),P([0]))+(v*x if l==2 else v)
                if b<a: pre[a,b+1,2]=pre.get((a,b+1,2),P([0]))+v
    # suffix backwards: S(rem2,rem3,last) ; b used twos, c used threes
    S={}
    for b in range(k,-1,-1):
        for c in range(b,-1,-1):
            for l in (1,2,3):
                if b==k and c==k: S[b,c,l]=P([1]);continue
                v=P([0])
                if b<k: v+=S[b+1,c,2]*(x if l==3 else 1)
                if c<b: v+=S[b,c+1,3]
                S[b,c,l]=v
    r=P([0])
    for b in range(k):
        for l in (1,2):
            v=pre.get((k-1,b,l))
            if v is not None: r+=v*(x if l==2 else 1)*S[b,0,1]
    return r
def nroots(p):
    return sum(1 for r,m in p.complex_roots() for _ in range(m) if r.imag==0)
prev=None
for k in range(1,int(sys.argv[1])+1):
    b=Bp(k)
    if k<=5: print(b.coeffs())
    if k>2:
        rt=sorted(float(r.real) for r,m in b.complex_roots() for _ in range(m)); im=all(r.imag==0 for r,m in b.complex_roots())
        il=None
        if prev: # interlace, deg k-1 vs k-2
            il=all(rt[i]<prev[i]<rt[i+1] for i in range(len(prev)))
        if k%10==0 or not im or il is False: print(k,b.degree(),im,il)
        prev=rt
