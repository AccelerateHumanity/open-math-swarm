"""Enumerate all injective fully supported Hom_Hec(M',M) for small classical types and compare with
the class generated as in Conjecture 5.25(b) (extended by Prop 5.3), closed under composition through all
classical intermediates, diagram automorphisms, and decoration / undecoration.
0-Hecke monoid of A,B,D is realised by sorting actions on one-line notation (signed for B,D)."""
import sys, itertools, math
from functools import lru_cache
def order(t):
    k,n=t
    return {'A':math.factorial(n+1),'B':2**n*math.factorial(n),'D':2**(n-1)*math.factorial(n)}[k]
def m(t,i,j):
    k,n=t
    if i==j: return 1
    if i>j:i,j=j,i
    if k=='D':
        if j==n: return 3 if i==n-2 else 2
        return 3 if j==i+1 else 2
    if j==i+1: return 4 if (k=='B' and j==n) else 3
    return 2
def ident(t): return tuple(range(t[1]+(t[0]=="A"),0,-1))
def act(t,w,i): # right Demazure product by s_i
    k,n=t; w=list(w)
    if k=='A' or i<n:
        if w[i-1]>w[i]: w[i-1],w[i]=w[i],w[i-1]
    elif k=='B':
        if w[-1]>0: w[-1]=-w[-1]
    else:
        if w[-2]+w[-1]>0: w[-2],w[-1]=-w[-1],-w[-2]
    return tuple(w)
@lru_cache(None)
def actJ(t,w,J):
    ch=True
    while ch:
        ch=False
        for i in J:
            v=act(t,w,i)
            if v!=w: w=v;ch=True
    return w
@lru_cache(None)
def mu(t,J,K): # length of shortest alternating product J K J.. equal to longest of J u K
    full=actJ(t,ident(t),tuple(sorted(set(J)|set(K))))
    w=ident(t);c=0
    while w!=full: w=actJ(t,w,(J,K)[c%2]);c+=1
    return c
def image_size(t,Js):
    e=ident(t);seen={e};fr=[e]
    while fr:
        nx=[]
        for w in fr:
            for J in Js:
                v=actJ(t,w,J)
                if v not in seen: seen.add(v);nx.append(v)
        fr=nx
    return len(seen)
def subsets(n): return [tuple(c) for r in range(1,n+1) for c in itertools.combinations(range(1,n+1),r)]
@lru_cache(None)
def inj(s,t):
    """all injective fully supported homs s->t, as tuples of sets"""
    r,n=s[1],t[1]
    if order(s)>order(t): return []
    S=subsets(n);out=[]
    def rec(p):
        i=len(p)+1
        if i>r:
            if len(set().union(*p))==n and image_size(t,p)==order(s): out.append(tuple(p))
            return
        for J in S:
            if all(mu(t,p[j-1],J)==m(s,j,i)==mu(t,J,p[j-1]) for j in range(1,i)): rec(p+[J])
    rec([]);return out
def autos(t):
    n=t[1]
    return [p for p in itertools.permutations(range(1,n+1)) if all(m(t,i,j)==m(t,p[i-1],p[j-1]) for i in range(1,n+1) for j in range(1,i))] if n<=6 else None
def I(a,b): return tuple(range(a,b+1))
def Jl(l): # l=(l1..lr) -> J_1..J_{r-1}
    r=len(l); a=[0]+[l[-1]+sum(l[:i-1]) for i in range(1,r+1)]
    return [I(a[i-1]+1,a[i+1]-1) for i in range(1,r)]
def Ar(r,M): return [l for x in range(1,M+1) for y in range(1,x+1) for z in range(1,y+1) for l in [(x,)*(r-2)+(y,z)] if sum(l)==M]
def gens(s,t):
    (k,r),(q,n)=s,t;G=[]
    if s==t: G.append(tuple((i,) for i in I(1,n)))
    if (k,q)==('A','A') and n>r>=2: G+=[tuple(Jl(l)) for l in Ar(r+1,n+1)]
    if (k,q)==('B','B') and n>r>=3:
        for x in range(1,n+1):
            for y in range(1,x+1):
                for z in range(1,y+1):
                    if x+(r-2)*y+z==n: G.append(tuple(Jl((y,)*(r-1)+(z,)))+(I(n-x+1,n),))
    if (k,q)==('B','D') and n-1>r>=3:
        for l in Ar(r,n):
            if l[0]==l[-2] and l[0]%2==0 and l[-1]>1:
                G.append(tuple(Jl(l))+((n,) if l[0]==2 else I(n+1-l[0],n),))
    if (k,q)==('B','A') and n==2*r-1: G.append(tuple((i,2*r-i) for i in I(1,r-1))+((r,),))
    if (k,q)==('B','A') and n==2*r: G.append(tuple((i,2*r+1-i) for i in I(1,r)))
    if (k,q)==('B','D') and n==r+1: G.append(tuple((i,) for i in I(1,r-1))+((r,r+1),))
    if s==('B',2):
        h={'A':n+1,'B':2*n,'D':2*n-2}[q]
        if h==4 and q!='D':
            od=tuple(i for i in I(1,n) if i%2);ev=tuple(i for i in I(1,n) if i%2==0);G+=[(od,ev)]
        if q=='B': G+=[(I(1,k_),I(l,n)) for l in range(2,(n+2)//2+1) for k_ in range(max(1,2*l-3),n)]
        if q=='D' and n>=5:
            N=n-1
            for k_ in range(2,-(-(N+2)//4)+(N+2)//4+1):
                if not(N%2==0 and k_==2): G.append((I(1,N),I(k_,N+1)))
        if t==('D',4): G+=[((1,2,3),J) for J in [(4,),(2,4),(2,3,4)]] # Lemma 5.17 connected ones (generous)
    return G
def orth(t,J,K): return all(m(t,j,k)==2 for j in J for k in K)
def close(s,t,C):
    AS,AT=autos(s),autos(t);C=set(C);st=list(C);allinj=set(inj(s,t))
    pool=allinj
    def dec(f,g): # g is a decoration of f
        K=[tuple(set(b)-set(a)) for a,b in zip(f,g)]
        return all(set(a)<=set(b) for a,b in zip(f,g)) and all(orth(t,K[i],f[i]) and all(set(K[i])<=set(f[j]) for j in range(len(f)) if j!=i) for i in range(len(f))) and all(orth(t,K[i],K[j]) for i in range(len(f)) for j in range(i))
    while st:
        f=st.pop()
        nb=[tuple(tuple(sorted(q[x-1] for x in f[p[i]-1])) for i in range(len(f))) for p in AS for q in AT]
        nb+=[g for g in pool if dec(f,g) or dec(g,f)]
        for g in nb:
            if g not in C: C.add(g);st.append(g)
    return C
TY=lambda N:[('A',n) for n in range(1,N+1)]+[('B',n) for n in range(2,N+1)]+[('D',n) for n in range(4,N+1)]
@lru_cache(None)
def gen(s,t):
    C=set(gens(s,t))
    for x in TY(t[1]):
        if x in(s,t) or x[1]<s[1] or (x[1] in (s[1],t[1]) and x[1]==t[1]==s[1]) or order(x)>order(t) or order(x)<order(s): continue
        if x[1]==t[1] : continue_equal=True
        for a in (inj(x,t) and gen(x,t)):
            for b in gen(s,x):
                C.add(tuple(tuple(sorted(set().union(*(a[i-1] for i in J)))) for J in b))
    return frozenset(close(s,t,C))
if __name__=='__main__':
    N=int(sys.argv[1]);R=int(sys.argv[2])
    for s in TY(R):
        if s==('A',1): continue
        for t in TY(N):
            if t[1]<s[1]: continue
            a=set(inj(s,t));g=gen(s,t)
            assert g<=a,(s,t,g-a)
            if a: print(s,t,'injective f.s.:',len(a),'generated:',len(g),'missing up to autos:',len({min(tuple(tuple(sorted(q[x-1] for x in f[p[i]-1])) for i in range(len(f))) for p in autos(s) for q in autos(t)) for f in a-g}),sorted(a-g)[:4],flush=True)
