"""g(rho_m,rho_m,lam) for all lam |- N_m via odd-part classes, and chi^lam(D_m)."""
import sys,pickle
from math import factorial
from fractions import Fraction
from collections import defaultdict
def odd_parts(n,mx):
    if n==0: yield (); return
    k=min(n,mx)
    if k%2==0:k-=1
    while k>0:
        for r in odd_parts(n-k,k): yield (k,)+r
        k-=2
# beta-set bitmask representation: strictly decreasing set with L beads
def add_ribbons(vec,k,L,mx):
    # multiply by p_k in Schur basis; states=bitmasks of L beads
    out=defaultdict(int)
    for b,c in vec.items():
        x=b
        while x:
            low=x&-x; x^=low
            t=low<<k
            if not b&t:
                between=b&(t-1)&~((low<<1)-1)
                s=-1 if bin(between).count('1')&1 else 1
                out[b^low^t]+=s*c
    return {a:c for a,c in out.items() if c}
def z(mu):
    r=1;d=defaultdict(int)
    for x in mu:d[x]+=1
    for x,e in d.items(): r*=x**e*factorial(e)
    return r
def mask(lam,L):
    lam=list(lam)+[0]*(L-len(lam)); b=0
    for i,x in enumerate(lam): b|=1<<(x+L-1-i)
    return b
def unmask(b,L):
    pos=[i for i in range(b.bit_length()) if b>>i&1][::-1]
    return tuple(p-(L-1-i) for i,p in enumerate(pos) if p>L-1-i)
def chars(m):
    """returns dict lam -> (g,chiD)"""
    N=m*(m+1)//2; L=N
    # chi^rho(mu) by recursion with removal
    from functools import lru_cache
    @lru_cache(None)
    def ch(b,mu):
        if not mu: return 1
        k=mu[0]; tot=0;x=b
        while x:
            low=x&-x;x^=low
            t=low>>k
            if t and not b&t:
                bt=b&(low-1)&~((t<<1)-1)
                s=-1 if bin(bt).count('1')&1 else 1
                tot+=s*ch(b^low^t,mu[1:])
        return tot
    Lr=m; rb=mask(range(m,0,-1),m)
    # g = sum_mu chi_rho(mu)^2/z_mu * p_mu, nested by trie (Horner)
    fN=factorial(N)
    wt={}
    for mu in odd_parts(N,N):
        c=ch(rb,mu)
        if c: wt[mu]=c*c*(fN//z(mu))
    D=tuple(x for x in range(2*m-1,0,-4))
    vac=mask((),L)
    # Horner: F(prefix)= sum over mu with given prefix of remaining; build from smallest parts first
    trie={}
    for mu,w in wt.items():
        t=trie
        for x in mu: t=t.setdefault(x,{})
        t[None]=w
    def ev(t):
        acc=defaultdict(int)
        for k,s in t.items():
            if k is None: acc[vac]+=s
            else:
                for a,c in add_ribbons(ev(s),k,L,N).items(): acc[a]+=c
        return acc
    G=ev(trie)
    v={vac:1}
    for k in D: v=add_ribbons(v,k,L,N)
    return {unmask(b,L):(c//fN if c%fN==0 else None,v.get(b,0)) for b,c in G.items()},{unmask(b,L):c for b,c in v.items()}
if __name__=="__main__":
    for m in range(3,int(sys.argv[1])+1):
        G,v=chars(m)
        assert all(x in G for x in v)
        pickle.dump(G,open(f"/root/lab/tmp/saxlC_{m}.pkl","wb"))
        rows=sorted((g-abs(x),lam,g,x) for lam,(g,x) in G.items())
        print(m,len(G)); 
        for r in rows[:14]:print("  ",r)
        rr=sorted(((abs(x)/g,lam,g,x) for lam,(g,x) in G.items() if x),reverse=True)
        print("  ratio"); 
        for r in rr[2:10]:print("  ",r)
