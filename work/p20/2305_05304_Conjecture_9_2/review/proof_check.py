"""Independent recomputation for the PROOF review. Uses only the plain definition of
N(w) (count positions i with w[i:i+2m]=a^(2m) and w[i+2m]!=a), not the Lean automaton."""
from itertools import product, combinations
from fractions import Fraction as Fr
def N(w,m):
    return sum(1 for i in range(len(w)-2*m) if not any(w[i:i+2*m]) and w[i+2*m]!=0)
def inS(w,m): return N(w,m)%2==1 and any(w[:m]) and any(w[-m:]) and len(w)>=m
# (words shorter than m have N=0, so they are never in S)
def par(w,m):                       # automaton of the Lean file
    r=0;p=0
    for c in w:
        if c==0: r+=1
        else: p^=(r>=2*m); r=0
    return p
# 1. automaton = definition; product-freeness, total length <= T
for q,m,T in [(2,1,15),(2,2,17),(3,1,10),(3,2,11)]:
    S={}; tot=0
    for n in range(T+1):
        S[n]=set()
        for w in product(range(q),repeat=n):
            assert par(w,m)==N(w,m)%2
            if inS(w,m): S[n].add(w)
    for i in range(T+1):
        for j in range(T+1-i):
            for x in S[i]:
                for y in S[j]:
                    tot+=1; assert x+y not in S[i+j]
    print("product-free",(q,m),"length<=",T,"pairs",tot,flush=True)
# 2. swap identity and anagram property in all contexts up to length 4
for q,m in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    P=(1,)+(0,)*(2*m)+(1,1); Q=(1,)+(0,)*(2*m-1)+(1,0,1)
    assert sorted(P)==sorted(Q) and len(P)==2*m+3
    C=[w for n in range(5) for w in product(range(q),repeat=n)]
    # also contexts made of long runs of a
    C+=[(1,)*s+(0,)*t+(1,)*u for s in(0,1) for t in range(5,2*m+3) for u in (0,1)]
    for x in C:
        for y in C: assert N(x+P+y,m)==N(x+Q+y,m)+1
    print("swap ok",(q,m),flush=True)
# 3. exact cancellation bound, prefix empty and prefix a^(2m), by definition-free DP
def dp(q,m,G,nmax,r0=0):
    """yield n, (sum chi*psi, #S, #S\\O_G) ; state=(run capped 2m, parity, psi parity, begins-with-a^m status)"""
    cap=2*m
    # b: number of leading a's so far (0..m-1), 'ok' once broken before m, 'bad' if reached m
    st={(min(r0,cap),0,0,0):1}
    for n in range(nmax+1):
        c=s=t=0
        for (r,p,g,b),v in st.items():
            c+=v*(1-2*p)*(1-2*g)
            if p and b=='ok' and r<m:
                s+=v
                if not g: t+=v
        yield n,c,s,t
        new={}
        for (r,p,g,b),v in st.items():
            for l in range(q):
                g2=g^(l in G)
                if l==0:
                    k=(min(r+1,cap),p,g2, b if b in('ok','bad') else ('bad' if b+1>=m else b+1))
                else:
                    k=(0,p^(r>=cap),g2,b if b in('ok','bad') else 'ok')
                new[k]=new.get(k,0)+v
        st=new
def subsets(q): return [set(c) for k in range(q+1) for c in combinations(range(q),k)]
for q,m in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    for G in subsets(q):
        for r0 in (0,1,2*m):
            for n,c,s,t in dp(q,m,G,120,r0):
                k,r=divmod(n,2*m+3)
                assert abs(c)<=(q**(2*m+3)-2)**k*q**r
        for n,c,s,t in dp(q,m,G,8,0):   # DP versus direct enumeration
            W=[w for w in product(range(q),repeat=n)]
            assert s==sum(inS(w,m) for w in W)
            assert t==sum(inS(w,m) and sum(l in G for l in w)%2==0 for w in W)
print("cancellation bound and DP ok",flush=True)
# 4. densities vs. predicted limits (1-q^-m)^2/2 and half of that; interval averages
for q,m,n0,L in [(2,3,4000,200),(2,4,12000,200),(2,5,30000,200),(3,2,6000,200),(3,3,30000,200)]:
    import numpy as np
    for G in subsets(q):
        if 0 in G and G!=set(range(q)) and q==3 and len(G)==2 and 2 in G: continue # symmetric to {0,1}
        # float DP, normalised
        cap=2*m; keys={}; 
        # build transition matrix lazily
        start=(0,0,0,0); keys={start:0}; todo=[start]; T=[]
        while todo:
            k=todo.pop(); r,p,g,b=k
            for l in range(q):
                g2=g^(l in G)
                k2=((min(r+1,cap),p,g2,b if b in('ok','bad') else ('bad' if b+1>=m else b+1)) if l==0
                    else (0,p^(r>=cap),g2,b if b in('ok','bad') else 'ok'))
                if k2 not in keys: keys[k2]=len(keys); todo.append(k2)
                T.append((keys[k],keys[k2]))
        M=np.zeros((len(keys),)*2)
        for i,j in T: M[i,j]+=1/q
        S=np.array([1.0 if k[1] and k[3]=='ok' and k[0]<m else 0 for k in keys])
        D=np.array([1.0 if k[1] and k[3]=='ok' and k[0]<m and not k[2] else 0 for k in keys])
        v=np.linalg.matrix_power(M,n0)[0]; a=b=0
        for _ in range(L): a+=v@S; b+=v@D; v=v@M
        e=(1-q**-m)**2/2
        if G: assert abs(b/L-e/2)<1e-3
        assert abs(a/L-e)<1e-3
        print((q,m),"Gamma",sorted(G),"d(S)=%.5f"%(a/L),"d(S-O)=%.5f"%(b/L),"predicted %.5f %.5f"%(e,e/2 if G else e),flush=True)
