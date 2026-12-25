"""Independent numerical check of Conjecture 2.2 of arXiv:2303.03291.
M_e is computed by Kleshchev's good-node recursion (Ford-Kleshchev / Brundan), NOT by the
rim description used in the proof; the rim (Mullineux symbol) relation is then compared with it."""
import sys
from fractions import Fraction as F
from functools import lru_cache
sys.setrecursionlimit(100000)

def transpose(l): return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()

def signature(l,e,r):
    """addable/removable nodes of residue r, top to bottom"""
    out=[]
    for i in range(len(l)+1):
        a=l[i] if i<len(l) else 0
        if a and (i==len(l)-1 or l[i+1]<a) and (a-1-i)%e==r: out.append(('R',i))
        if (i==0 or l[i-1]>a) and (a-i)%e==r: out.append(('A',i))
    return out
def good(l,e,r):
    """(good row or None, cogood row or None) on e-regular partitions.
    Removable A is normal if for every addable B above A: #removable strictly between >= #addable
    from B down to A; good = highest... = the normal node left after cancelling with lowest position."""
    # reading top to bottom, an addable node above cancels a removable node below it
    adds=[]; normal=[]
    for t,i in signature(l,e,r):
        if t=='A': adds.append(i)
        elif adds: adds.pop()
        else: normal.append(i)
    return (normal[-1] if normal else None),(adds[0] if adds else None)
def rem(l,i): return tuple(x for x in l[:i]+(l[i]-1,)+l[i+1:] if x)
def add(l,i): return l+(1,) if i==len(l) else l[:i]+(l[i]+1,)+l[i+1:]
@lru_cache(None)
def mull(l,e):
    if not l: return ()
    for r in range(e):
        g,_=good(l,e,r)
        if g is not None:
            m=mull(rem(l,g),e)
            _,c=good(m,e,(-r)%e)
            return add(m,c)
def gen(l,e):
    nu=[];rho=[]
    for a in sorted(set(l),reverse=True):
        q,s=divmod(l.count(a),e); nu+=[a]*s; rho+=[a]*q
    out=list(mull(tuple(nu),e))
    for a in transpose(tuple(rho)): out+=[a]*e
    return tuple(sorted(out,reverse=True))
def cross(l,e): return transpose(gen(l,e))

# rim description, as in the Lean file
def erim(l,e):
    t=e; out=[]
    for i,a in enumerate(l):
        n=a-(l[i+1] if i+1<len(l) else 1)+1
        r=min(t,n); out.append(r); t=e if r==t else t-r
    return out
def symrel(l,m,e):
    while l or m:
        if not l or not m: return False
        x=erim(l,e); y=erim(m,e); A=sum(x)
        if sum(y)!=A or len(l)+len(m)!=A+(A%e!=0): return False
        l=tuple(a-b for a,b in zip(l,x) if a>b); m=tuple(a-b for a,b in zip(m,y) if a>b)
    return True
def parts(n,mx=None):
    if n==0: yield (); return
    for a in range(min(n,mx or n),0,-1):
        for r in parts(n-a,a): yield (a,)+r

def testrel(N):
    for n in range(N+1):
        for e in range(2,n+3):
            reg=[l for l in parts(n) if all(l.count(a)<e for a in set(l))]
            for l in reg:
                assert mull(mull(l,e),e)==l
                assert [m for m in reg if symrel(l,m,e)]==[mull(l,e)],(l,e)
    print("rim relation = good-node Mullineux map, unique, all n<=",N)

def farey(p): return sorted({F(r,s) for s in range(1,p+1) for r in range(1,s)})
def run(p):
    W=farey(p); st=(1,)*p; left={}; right={}
    for w in W: left[w]=st; st=cross(st,w.denominator); right[w]=st
    for m in range(1,p):
        assert left[F(m,p)]==(1,)*p and right[F(m,p)]==(p,)
    for m in range(1,p-1):
        I=[w for w in W if F(m,p)<w<F(m+1,p)]
        g=I[0].denominator; a,c,b,d=g-1,p//(g-1),p%(g-1),1
        i=0
        while True:
            w=I[i]; assert w.denominator==a+d
            cur=(a,)*c+((b,)*d if b else ())
            nxt=c+d+a-b
            i+=1
            while i<len(I) and not(b and I[i].denominator==nxt):
                assert right[w]==cur==right[I[i]],(p,m); i+=1
            assert right[w]==cur
            if b==0: assert i==len(I) and cur==(1,)*p; break
            k,l=divmod(b,a-b); a,c,b,d=a-b,c*(k+1)+d*k,l,c+d
if __name__=="__main__":
    testrel(9)
    for p in range(2,int(sys.argv[1])+1):
        if all(p%q for q in range(2,p)):
            mull.cache_clear(); run(p); print("p =",p,"ok",flush=True)
