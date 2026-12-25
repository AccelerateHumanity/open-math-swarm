"""Independent test of Conjecture 5.12 on honest torsion classes.
Q = oriented n-cycle, W = (cycle)^m, field F_p (p not dividing m). P(Q,W) is the cyclic Nakayama algebra with
all paths of length nm-1 zero.  For n=3, m>=2 the mutated quiver has a 2-cycle (degenerate potential).
The indecomposables of P(mu_0(Q,W)) are computed with the mutation of decorated representations of
Derksen-Weyman-Zelevinsky (I, (10.6)-(10.10)); torsion classes = Hom-closed sets of indecomposables.
Check: Tors(P(mu_0(Q,W))) is the flip of Tors(P(Q,W)) at the atom add S_0, the two sides being {S'_0 in T'}, {S'_0 not in T'}."""
import sys, itertools, networkx as nx
P=5
def mul(A,B,r,k,c): return [[sum(A[i][l]*B[l][j] for l in range(k))%P for j in range(c)] for i in range(r)]
def rref(M,c):
    M=[r[:] for r in M]; piv=[]; r=0
    for j in range(c):
        s=next((i for i in range(r,len(M)) if M[i][j]%P),None)
        if s is None: continue
        M[r],M[s]=M[s],M[r]; v=pow(M[r][j],-1,P); M[r]=[x*v%P for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][j]: f=M[i][j]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        piv.append(j); r+=1
    return M[:r],piv
def ker(M,c):
    R,piv=rref(M,c); out=[]
    for f in range(c):
        if f in piv: continue
        v=[0]*c; v[f]=1
        for i,j in enumerate(piv): v[j]=-R[i][f]%P
        out.append(v)
    return out
def cols(M,r,c): return [[M[i][j] for i in range(r)] for j in range(c)]
def extend(basis,vecs,d):
    """vectors of vecs which complete the independent list basis to a basis of the span"""
    cur=[b[:] for b in basis]; add=[]
    for v in vecs:
        if len(rref(cur+[v],d)[1])>len(cur): cur.append(v); add.append(v)
    return add
def coords(basis,d):
    """matrix sending vectors of k^d to coordinates in basis (a basis of k^d)"""
    M=[[basis[j][i] for j in range(d)]+[int(i==k) for k in range(d)] for i in range(d)]
    R,_=rref(M,2*d); return [r[d:] for r in R]
def homdim0(M,N,arrows):
    d,f=M; e,g=N; off={}; t=0
    for v in d: off[v]=t; t+=d[v]*e[v]
    if t==0: return True
    eq=[]
    for a,(s,h) in arrows.items():      # phi_h f_a = g_a phi_s
        for i in range(e[h]):
            for j in range(d[s]):
                r=[0]*t
                for l in range(d[h]): r[off[h]+i*d[h]+l]+=f[a][l][j]
                for l in range(e[s]): r[off[s]+l*d[s]+j]-=g[a][i][l]
                eq.append([x%P for x in r])
    return len(rref(eq,t)[1])==t
def tors(ind,arrows):
    N=range(len(ind)); perp=[frozenset(i for i in N if homdim0(ind[i],ind[j],arrows)) for j in N]
    S={frozenset(N)}; todo=list(S)
    while todo:
        x=todo.pop()
        for p in perp:
            y=x&p
            if y not in S: S.add(y); todo.append(y)
    return S
def hasse(S):
    S=sorted(S,key=len); G=nx.DiGraph(); G.add_nodes_from(S)
    for i,x in enumerate(S):
        up=[]
        for y in S[i+1:]:
            if x<y and not any(u<y for u in up): up.append(y); G.add_edge(x,y)
    return G
def run(n,m):
    ar={i:(i,(i+1)%n) for i in range(n)}; L=n*m-1; ind=[]; new=[]
    arn={i:ar[i] for i in range(1,n-1)}; arn['ba']=(n-1,1); arn['b*']=(1,0); arn['a*']=(0,n-1)
    for s in range(n):
        for l in range(1,L+1):          # uniserial, top s, length l
            pos=[(s+k)%n for k in range(l)]; d={v:pos.count(v) for v in range(n)}
            idx=[pos[:k].count(pos[k]) for k in range(l)]
            f={i:[[0]*d[i] for _ in range(d[(i+1)%n])] for i in range(n)}
            for k in range(l-1): f[pos[k]][idx[k+1]][idx[k]]=1
            if s==0 and l==1: S0=len(ind)
            ind.append((d,f))
            if s==0 and l==1: continue
            # mutation at 0; in-arrow a=n-1 from n-1, out-arrow b=0 to 1
            di,dk,do=d[n-1],d[0],d[1]
            al,be=f[n-1],f[0]
            g=[[int(i==j) for j in range(do)] for i in range(do)]; v=1
            for _ in range(L-1): w=(v+1)%n; g=mul(f[v],g,d[w],d[v],do); v=w
            assert v==n-1
            g=[[m*x%P for x in r] for r in g]
            imb=extend([],cols(be,do,dk),do); K=ker(g,do); X1=extend(imb,K,do)
            Y=extend(imb+X1,[[int(i==j) for i in range(do)] for j in range(do)],do)
            C=coords(imb+X1+Y,do); a1=C[len(imb):len(imb)+len(X1)]   # pi rho
            img=extend([],cols(g,di,do),di); Ka=ker(al,di) if dk else [[int(i==j) for i in range(di)] for j in range(di)]
            X3=extend(img,Ka,di); Z=extend(img+X3,[[int(i==j) for i in range(di)] for j in range(di)],di)
            C2=coords(img+X3+Z,di)[:len(img)]; a2=mul(C2,g,len(img),di,do)
            nk=len(X1)+len(img)+len(X3)
            bs=[[-x%P for x in r] for r in a1+a2]+[[0]*do for _ in X3]
            full=[[0]*di for _ in X1]+img+X3
            as_=[[full[j][i] for j in range(nk)] for i in range(di)]
            d2=dict(d); d2[0]=nk; f2={i:f[i] for i in range(1,n-1)}
            f2['ba']=mul(be,al,do,dk,di) if dk else [[0]*di for _ in range(do)]
            f2['b*']=bs; f2['a*']=as_
            # relations of the mutated potential: d_[ba], d_a*, d_b*
            assert all((x+y)%P==0 for r,q in zip(g,mul(as_,bs,di,nk,do)) for x,y in zip(r,q))
            assert not any(any(r) for r in mul(bs,f2['ba'],nk,do,di)); assert not any(any(r) for r in mul(f2['ba'],as_,do,di,nk))
            new.append((d2,f2))
    S1=len(new); new.append(({v:int(v==0) for v in range(n)},{a:[[0]*int(s==0) for _ in range(int(h==0))] for a,(s,h) in arn.items()}))
    T,T2=tors(ind,ar),tors(new,arn); G,G2=hasse(T),hasse(T2)
    F=nx.DiGraph(); F.add_nodes_from((x,{'s':S0 in x}) for x in G)
    for x,y in G.edges: F.add_edge(*((y,x) if S0 not in x and S0 in y else (x,y)))
    for x in G2: G2.nodes[x]['s']=S1 not in x
    ok=nx.is_isomorphic(F,G2,node_match=lambda a,b:a['s']==b['s'])
    print(f"n={n} m={m}: {len(ind)} indecomposables, |Tors|={len(T)},{len(T2)}; flip isomorphic: {ok}; L isomorphic to L': {nx.is_isomorphic(G,G2)}",flush=True)
    assert ok
for n,m in [(3,1),(3,2),(3,3),(4,1),(4,2),(5,1)]: run(n,m)
