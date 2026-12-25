"""MEANING review. (A) a transcription of the Lean definitions eRim/removeRim/MullineuxRel is compared, on all
e-regular partitions of n<=NMAX, with two definitions printed in Dimakis-Yue arXiv:1711.05006: Theorem 2.10
(good / co-good boxes) and Definitions 2.12-2.13 (operator X_b). (B) Swarm.Statement is evaluated clause by clause.
(C) the paper's Example 2.1 (p=29). (D) the other order, M_e(mu^t), is tested on (1^p)."""
import sys
from fractions import Fraction as F
sys.setrecursionlimit(10**5)
T=lambda l: tuple(sum(x>j for x in l) for j in range(l[0])) if l else ()
def eRim(e,t,l):                      # Lean eRim
    o=[]
    for i,a in enumerate(l):
        if i==len(l)-1: o.append(min(t,a))
        else:
            n=a-l[i+1]+1; o.append(min(t,n)); t=e if t<=n else t-n
    return o
def rrim(e,l): return tuple(x for x in (a-b for a,b in zip(l,eRim(e,e,l))) if x>0)
def rel(e,l,m):                       # Lean MullineuxRel
    while l or m:
        if not l or not m: return False
        A=sum(eRim(e,e,l))
        if A!=sum(eRim(e,e,m)) or len(l)+len(m)!=A+(A%e!=0): return False
        l,m=rrim(e,l),rrim(e,m)
    return True
def X(b,l):                           # DY Def 2.13, = (M_b l)^t ; rim built from boxes, independently of eRim
    out=[]
    while l:
        k=len(l); cells=[]; S=set((i,j) for i in range(k) for j in range(l[i]))
        rim=sorted((c for c in S if (c[0]+1,c[1]+1) not in S),key=lambda c:(c[0],-c[1]))
        i=0; rem=[0]*k
        while i<len(rim):
            piece=rim[i:i+b]
            for c in piece: rem[c[0]]+=1
            last=piece[-1][0]; i+=len(piece)
            while i<len(rim) and rim[i][0]<=last: i+=1
        phi=sum(rem); mu=[a-r for a,r in zip(l,rem)]
        J=[x+1 for x in mu[:-1]]+[mu[-1]+(phi%b==0)]
        out.append(sum(l)-sum(J)); l=tuple(x for x in J if x)
    return tuple(x for x in out if x)
def word(l,b,i):                      # southwest to northeast RA word
    w=[]
    for r in range(len(l),-1,-1):
        a=l[r] if r<len(l) else 0
        if (r==0 or l[r-1]>a) and (a-r)%b==i: w.append(('A',r))
        if a and (r==len(l)-1 or l[r+1]<a) and (a-1-r)%b==i: w.append(('R',r))
    return w
def cancel(w,x,y):
    s=[]
    for c in w:
        if s and s[-1][0]==x and c[0]==y: s.pop()
        else: s.append(c)
    return [r for t,r in s if t=='R']
def rm(l,r): return tuple(x for x in l[:r]+(l[r]-1,)+l[r+1:] if x)
def T210(l,b):                        # DY Theorem 2.10
    seq=[]
    while l:
        for i in range(b):
            c=cancel(word(l,b,i),'R','A')
            if c: l=rm(l,c[0]); seq.append(i); break
    m=()
    for i in reversed(seq):
        c=[]
        for r in range(len(m)+1):
            if r==len(m): q=m+(1,)
            elif r==0 or m[r-1]>m[r]: q=m[:r]+(m[r]+1,)+m[r+1:]
            else: continue
            g=cancel(word(q,b,i),'A','R')
            if g and g[-1]==r: c.append(q)
        assert len(c)==1; m=c[0]
    return m
def parts(n,mx):
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def split(e,l):
    nu=[];rho=[]
    for a in sorted(set(l),reverse=True):
        q,s=divmod(l.count(a),e); nu+=[a]*s; rho+=[a]*q
    return tuple(nu),tuple(rho)
def cross(e,l):
    nu,rho=split(e,l); M=T(X(e,nu))
    assert rel(e,nu,M) and all(M.count(a)<e for a in set(M))
    return T(tuple(sorted(M+tuple(a for a in T(rho) for _ in range(e)),reverse=True)))
def partA(N):
    cnt=0
    assert T210((5,4,2),4)==X(4,(5,4,2))==(4,2,2,2,1)      # DY Example 2.11
    for n in range(N+1):
        P=list(parts(n,n))
        for e in range(2,n+3):
            R=[l for l in P if all(l.count(a)<e for a in set(l))]
            for l in R:
                x=X(e,l); assert T210(l,e)==x
                if n<=10: assert [m for m in R if rel(e,l,m)]==[T(x)]
                else: assert rel(e,l,T(x))
                cnt+=1
    print("A: all three definitions agree, n<=",N,"pairs",cnt)
def partB(p):
    W=sorted({F(a,b) for a in range(1,p+1) for b in range(1,p+1) if a<b}); s=(1,)*p; L={};R={}
    for w in W: L[w]=s; s=cross(w.denominator,s); R[w]=s
    for m in range(1,p): assert L[F(m,p)]==(1,)*p and R[F(m,p)]==(p,)
    dia=lambda P:(P[0],)*P[1]+((P[2],)*P[3] if P[2] else ())
    longest=0
    for m in range(1,p-1):
        I=[w for w in W if F(m,p)<w<F(m+1,p)]; assert I and I[0]==min(w for w in W if w>F(m,p))
        w=I[0]; g=w.denominator; a,c,b,d=g-1,p//(g-1),p%(g-1),1; i=0; tr=[(w,dia((a,c,b,d)))]
        while dia((a,c,b,d))!=(1,)*p:
            assert w.denominator==a+d and 0<b<a
            nx=[v for v in I if v>w and v.denominator==c+d+a-b]; assert len(nx)==1; v=nx[0]
            assert all(R[x]==dia((a,c,b,d)) for x in I if w<=x<v)
            k,l=divmod(b,a-b); old=dia((a,c,b,d)); a,c,b,d=a-b,c*(k+1)+d*k,l,c+d; w=v; i+=1
            assert old!=dia((a,c,b,d)); tr.append((w,dia((a,c,b,d))))
        assert w.denominator==a+d and all(R[x]==(1,)*p for x in I if x>=w)
        longest=max(longest,i)
        if p==29 and m==2: # interval containing 2/19 = 0.105.. is (3/29,4/29)
            pass
        if p==29 and F(2,19) in [t[0] for t in tr]: print("C:",m,[(str(x),y) for x,y in tr])
    return longest
if __name__=="__main__":
    partA(int(sys.argv[1]))
    for p in range(2,int(sys.argv[2])+1):
        if all(p%q for q in range(2,p)): print("B: p",p,"ok, max N",partB(p),flush=True)
    for p in (3,5,7,11): print("D: M_p applied to (1^p)^t:",p,T(X(p,(p,))))
