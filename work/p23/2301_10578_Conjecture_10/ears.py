"""Ear scheme.  Start with an edge s t (s<t), d1(s)=0, d2(t)=0.  Add an ear a x1..xk b (a<b in the current order):
allowed if k=1 or k = 1-d1(a)-d2(b) mod 3; new d1(x_i)=d1(a)+i, d2(x_i)=d2(b)+k+1-i, x's inserted right after a.
A spanning sequence of such ears yields a strongly proper connected 3-colouring (checked independently by check())."""
import networkx as nx, random, sys
def cubic3(nmax):
    lev=[nx.complete_graph(4)]; out={4:lev}
    for n in range(6,nmax+1,2):
        B={}
        for G in lev:
            Es=list(G.edges)
            for i in range(len(Es)):
                for j in range(i):
                    H=G.copy();x,y=n-2,n-1
                    for w,(a,b) in ((x,Es[i]),(y,Es[j])): H.remove_edge(a,b);H.add_edge(a,w);H.add_edge(w,b)
                    H.add_edge(x,y)
                    h=nx.weisfeiler_lehman_graph_hash(H,iterations=4)+str(sorted(sum(1 for _ in nx.single_source_shortest_path_length(H,v,2)) for v in H))+str(sorted(nx.triangles(H).values()))
                    L=B.setdefault(h,[])
                    if not any(nx.is_isomorphic(H,K) for K in L): L.append(H)
        lev=[H for L in B.values() for H in L]; out[n]=lev
    return out
def attempt(G,rng,s=None,t=None):
    if s is None: s,t=rng.choice(list(G.edges)); 
    if rng.random()<.5: s,t=t,s
    order=[s,t]; d1={s:0}; d2={t:0}; p1={}; p2={}
    n=len(G)
    while len(order)<n:
        S=set(order); pos={v:i for i,v in enumerate(order)}; found=None
        As=[a for a in order if any(x not in S for x in G[a])]; rng.shuffle(As)
        budget=[4000]
        def dfs(path,a):
            budget[0]-=1
            if budget[0]<0: return None
            nb=list(G[path[-1]]); rng.shuffle(nb)
            for y in nb:
                if y in S:
                    if y!=a and pos[a]<pos[y] and y!=s:
                        k=len(path)
                        if k==1 or (k-1+d1[a]+d2[y])%3==0: return path,y
                elif y not in path:
                    r=dfs(path+[y],a)
                    if r: return r
            return None
        for a in As:
            if a==t: continue
            X=[x for x in G[a] if x not in S]; rng.shuffle(X)
            for x in X:
                budget[0]=4000
                r=dfs([x],a)
                if r: found=(a,)+r; break
            if found: break
        if not found: return None,len(order)
        a,P,b=found;k=len(P)
        for i,x in enumerate(P,1):
            d1[x]=d1[a]+i; d2[x]=d2[b]+k+1-i; p1[x]=P[i-2] if i>1 else a; p2[x]=P[i] if i<k else b
        q=pos[a]+1; order[q:q]=P
    col={frozenset((s,t)):1}
    for x in p1:
        for e,c in ((frozenset((x,p1[x])),(-d1[p1[x]])%3),(frozenset((x,p2[x])),(d2[p2[x]]+2)%3)):
            assert col.get(e,c)==c; col[e]=c
    return col,n
def check(G,col):
    """independent brute force check with simple paths, increasing colours"""
    ok=set()
    for u in G:
        st=[((u,),None)]
        while st:
            P,c=st.pop()
            if len(P)>1: ok.add(frozenset((u,P[-1])))
            for y in G[P[-1]]:
                if y not in P:
                    e=col.get(frozenset((P[-1],y)))
                    if e is not None and (c is None or e==(c+1)%3): st.append((P+(y,),e))
    n=len(G); return len(ok)==n*(n-1)//2
if __name__=='__main__':
    rng=random.Random(1); D=cubic3(int(sys.argv[1]))
    for n,L in D.items():
        w=0;bad=0
        for G in L:
            for t in range(3000):
                c,m=attempt(G,rng)
                if c: break
            else: bad+=1; print('FAIL',n,list(G.edges),flush=True); continue
            w=max(w,t+1)
            if n<=12: assert check(G,c)
        print(n,len(L),'graphs, fail',bad,'max tries',w,flush=True)
