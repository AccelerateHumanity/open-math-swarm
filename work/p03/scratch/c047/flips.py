# Cambrian lattices of finite Coxeter groups as sortable elements; for each x take the unique flip-equivalent order
# with least element x (Nagano, Flip of lattices, Thm 4.16) and test lattice / polygonal / degree regular / antipode u
import sys, itertools, numpy as np
from math import cos, pi
def cox(t):
    typ,n=t[0],int(t[1:]) 
    M={}
    if typ=='A': M={(i,i+1):3 for i in range(n-1)}
    if typ=='B': M={(i,i+1):3 for i in range(n-1)}; M[(0,1)]=4
    if typ=='D': M={(i,i+1):3 for i in range(n-2)}; M[(n-3,n-1)]=3
    if typ=='F': M={(0,1):3,(1,2):4,(2,3):3}
    if typ=='H': M={(i,i+1):3 for i in range(n-1)}; M[(0,1)]=5
    return n,M
def build(t):
    n,M=cox(t)
    B=np.eye(n)
    for (i,j),m in M.items(): B[i,j]=B[j,i]=-cos(pi/m)
    # roots
    def refl(i,v): v=np.array(v); w=v.copy(); w[i]-=2*(B[i]@v); return w
    key=lambda v: tuple(int(round(x*1e6)) for x in v)
    roots={};L=[]
    st=[np.eye(n)[i] for i in range(n)]
    for v in st:
        roots[key(v)]=len(L);L.append(v)
    k=0
    while k<len(L):
        for i in range(n):
            w=refl(i,L[k])
            if key(w) not in roots: roots[key(w)]=len(L);L.append(w)
        k+=1
    pos=[r for r in range(len(L)) if min(L[r])>-1e-9]
    act=[[roots[key(refl(i,v))] for v in L] for i in range(n)]
    return n,M,L,pos,act
def cambrian(t,c):
    """c-sortable elements by c-sorting words; inversion sets as bitmasks; order = inclusion"""
    n,M,L,pos,act=build(t)
    ip={r:k for k,r in enumerate(pos)}
    els={}
    # enumerate c-sorting words: w=c_{K1}c_{K2}.. K1>=K2..; w given as perm on roots
    ident=tuple(range(len(L)))
    def rec(w,inv,K):
        els[inv]=1
        # choose next nonempty subset K' of K, word must be reduced
        for bits in range(1,1<<len(K)):
            Kp=[K[i] for i in range(len(K)) if bits>>i&1]
            ww=w;ii=inv;ok=True
            for s in Kp:
                r=ww[s] # root w(alpha_s)
                if r not in ip: ok=False;break
                ii|=1<<ip[r]
                ww=tuple(ww[act[s][x]] for x in range(len(L)))
            if ok: rec(ww,ii,Kp)
    rec(ident,0,list(c))
    return list(els)
def covers(E):
    E=sorted(E,key=lambda s:bin(s).count('1'));N=len(E)
    up=[[j for j in range(N) if j!=i and E[i]&E[j]==E[i]] for i in range(N)]
    cov=[]
    for i in range(N):
        for j in up[i]:
            if not any(k!=j and E[k]&E[j]==E[k] for k in up[i]): cov.append((i,j))
    return N,cov
def upsets(N,cov):
    out=[[] for _ in range(N)];ind=[0]*N
    for a,b in cov: out[a].append(b);ind[b]+=1
    st=[i for i in range(N) if ind[i]==0];top=[]
    while st:
        a=st.pop();top.append(a)
        for b in out[a]:
            ind[b]-=1
            if ind[b]==0: st.append(b)
    assert len(top)==N
    U=[0]*N
    for a in reversed(top):
        U[a]=1<<a
        for b in out[a]: U[a]|=U[b]
    return U,top,out
def islattice(N,cov):
    U,top,out=upsets(N,cov)
    if sum(u==(1<<N)-1 for u in U)!=1: return False
    S=set(U)
    tops=[a for a in range(N) if not out[a]]
    if len(tops)!=1: return False
    return all((U[a]&U[b]) in S for a in range(N) for b in range(a))
def joinf(U):
    d={u:i for i,u in enumerate(U)}
    return lambda a,b:d[U[a]&U[b]]
def flip(N,cov,a):
    U,_,_=upsets(N,cov);B=U[a]
    return [(y,x) if (B>>y&1) and not (B>>x&1) else (x,y) for x,y in cov]
def allorders(N,cov):
    bot=[i for i in range(N) if all(b!=i for a,b in cov)][0]
    res={bot:cov};q=[bot]
    for x in q:
        for a in [b for (z,b) in res[x] if z==x]:
            if a not in res: res[a]=flip(N,res[x],a);q.append(a)
    return res
def polygonal(N,cov):
    U,_,out=upsets(N,cov);j=joinf(U)
    for x in range(N):
        for a,b in itertools.combinations(out[x],2):
            t=j(a,b)
            I=[z for z in range(N) if U[x]>>z&1 and U[z]>>t&1]
            Is=set(I)
            if any(sum(1 for w in out[z] if w in Is)!=1 for z in I if z not in(x,t)): return False
            if sum(1 for w in out[x] if w in Is)!=2: return False
    return True
if __name__=="__main__" and "u" not in sys.argv:
    for t in sys.argv[1:]:
        n,M=cox(t)
        bad=0;cs=set()
        for c in itertools.permutations(range(n)):
            k=tuple(c.index(i)<c.index(j) for (i,j) in M)
            if k in cs: continue
            cs.add(k)
            N,cov=covers(cambrian(t,c))
            R=allorders(N,cov);assert len(R)==N
            lat=sum(islattice(N,R[x]) for x in R)
            pol=all(polygonal(N,R[x]) for x in R) if lat==N and N<300 else None
            print(t,c,"elements",N,"lattices",lat,"polygonal",pol,flush=True)
            if len(cs)>=2 and N>400: break
