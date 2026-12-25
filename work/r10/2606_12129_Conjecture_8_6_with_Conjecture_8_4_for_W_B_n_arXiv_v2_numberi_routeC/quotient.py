"""Q_L, Q_H on the quotient ^JW of B_n (J=S\\{s_k}): explicit coordinates, checks of the lattice
property and comparison with the sorting orders of the words (i),(ii) of Conjecture 8.6."""
import itertools
from verify import lenB
def quotient(n,k):
    m=n-k
    for t in itertools.product('N0P',repeat=n):
        if t.count('0')!=m: continue
        p=t.count('P'); N=iter(range(-n,-(m+p))); Z=iter(range(-m,0)); P=iter(range(m+1,m+p+1))
        yield t,tuple(next({'N':N,'0':Z,'P':P}[c]) for c in t)
def coordL(t,k):
    n=len(t); b=[i+1 for i,c in enumerate(t) if c=='N']; b+= [n+1]*(k-len(b))
    r=[c for c in t if c!='N']; d=[i+1 for i,c in enumerate(r) if c=='0']
    return tuple(b+d)
def coordH(t,k):
    n=len(t); e=[-(i+1) for i,c in enumerate(t) if c=='P']; e+=[-(n+1)]*(k-len(e))
    r=[c for c in t if c!='P']; d=[-(i+1) for i,c in enumerate(r) if c=='0']
    return tuple(e+d)
def words(n,k):
    pi=[]; om=[]
    for i in range(1,k+1): pi+=list(range(k,n+1))+list(range(n-1,i-1,-1))
    for j in range(k,n): om+=list(range(j,j-k,-1))
    for i in range(1,k+1): om+=list(range(n,i-1,-1))
    return pi,om
def act(x,s):
    x=list(x); n=len(x)
    if s==n: x[-1]=-x[-1]
    else: x[s-1],x[s]=x[s],x[s-1]
    return tuple(x)
def sortsets(w,n):
    """position set of the lexicographically first reduced subword, for every element"""
    best={tuple(range(-n,0)):()}
    for i,s in enumerate(w):
        new={}
        for x,p in best.items():
            y=act(x,s)
            if lenB(y)==lenB(x)+1:
                q=p+(i,)
                if y not in best or q<best[y]: new[y]=q
        best.update(new)
    return best
def le(a,b): return all(p<=q for p,q in zip(a,b))
if __name__=='__main__':
    for n in range(1,7):
        for k in range(1,n+1):
            Q=list(quotient(n,k)); cl={x:coordL(t,k) for t,x in Q}; ch={x:coordH(t,k) for t,x in Q}
            for c in (cl,ch):
                S=set(c.values()); assert len(S)==len(Q)
                if n<=5: assert all(tuple(map(max,a,b)) in S and tuple(map(min,a,b)) in S for a in S for b in S)
                z=sum(c[tuple(range(-n,0))]); assert all(lenB(x)==sum(c[x])-z for x in c)
            res=[]
            for w in words(n,k):
                b=sortsets(w,n); assert len(w)==2*(n-k)*k+k*(k+1)//2 and set(b)>=set(cl)
                ss={x:frozenset(b[x]) for x in cl}
                res.append(''.join(nm for nm,c in(('L',cl),('H',ch)) if all((ss[x]<=ss[y])==le(c[x],c[y]) for x in cl for y in cl)))
            print(n,k,len(Q),res,flush=True)
