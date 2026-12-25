"""Referee test, independent of verify_tors.py: for nondegenerate Dynkin QPs Hasse(Tors P(Q,W)) is the oriented
exchange graph (edges oriented by the sign of c-vectors). For every quiver Q in the mutation class and every
vertex k: build the oriented exchange graphs based at Q and at mu_k(Q), and test that the second is the first with
exactly the edges with c-vector +-e_k reversed, that these are exactly the edges joining {S in T} to {S not in T},
that both sides keep their order (transitive closures), and that both posets are lattices (when small)."""
import sys, networkx as nx
def mut(B,C,k):
    n=len(B)
    s=1 if all(x>=0 for x in C[k]) else -1
    assert all(s*x>=0 for x in C[k]) and any(C[k])
    B2=[[-B[i][j] if k in(i,j) else B[i][j]+(abs(B[i][k])*B[k][j]+B[i][k]*abs(B[k][j]))//2 for j in range(n)] for i in range(n)]
    # rows C[j] = c-vectors
    C2=[[-x for x in C[k]] if j==k else [x+max(s*B[k][j],0)*y for x,y in zip(C[j],C[k])] for j in range(n)]
    return B2,C2
def canon(C): return frozenset(map(tuple,C))
def graph(B):
    """vertices = c-vector sets; walk remembers mutation words"""
    n=len(B); I=[[int(i==j) for j in range(n)] for i in range(n)]
    st={canon(I):(B,I)}; todo=[canon(I)]; word={canon(I):()}; E={}
    while todo:
        x=todo.pop(); b,c=st[x]
        for k in range(n):
            b2,c2=mut(b,c,k); y=canon(c2)
            if y not in st: st[y]=(b2,c2); word[y]=word[x]+(k,); todo.append(y)
            E[(x,y)]=tuple(c[k])
    return st,word,E
def lattice(G):
    R={v:frozenset(nx.descendants(G,v))|{v} for v in G}; L=list(G); s=set(R.values())
    return all((R[a]&R[b]) in s for i,a in enumerate(L) for b in L[:i])
def test(B,k,lat):
    n=len(B); st,word,E=graph(B); I=[[int(i==j) for j in range(n)] for i in range(n)]
    B1,_=mut(B,I,k); st1,word1,E1=graph(B1); assert len(st)==len(st1)
    # identify seed x of the first with a seed of the second by the word (k,)+word[x]
    phi={}
    for x,w in word.items():
        b,c=B1,I
        for j in (k,)+w: b,c=mut(b,c,j)
        phi[x]=canon(c)
    assert len(set(phi.values()))==len(st)
    e=tuple(int(i==k) for i in range(n)); me=tuple(-x for x in e); rev=0
    pos=lambda c: all(t>=0 for t in c)
    G=nx.DiGraph(); H=nx.DiGraph()
    for (x,y),c in E.items():
        c1=E1[(phi[x],phi[y])]
        flip=pos(c)!=pos(c1); assert flip==(c in (e,me)); assert (c in(e,me))==(c1 in(e,me)); rev+=flip
        if not pos(c): G.add_edge(x,y)      # up = towards the larger torsion class (convention irrelevant)
        if not pos(c1): H.add_edge(phi[x],phi[y])
    # removing the reversed edges splits the graph in exactly two parts, A down-set, and orders inside agree
    F=nx.DiGraph((((y,x) if E[(x,y)] in(e,me) else (x,y)) for x,y in G.edges)); assert nx.is_directed_acyclic_graph(F)
    assert set((phi[x],phi[y]) for x,y in F.edges)==set(H.edges)
    U=nx.Graph((x,y) for x,y in G.edges if E[(x,y)] not in(e,me)); U.add_nodes_from(G)
    comp=nx.number_connected_components(U)
    src=[ (x,y) for x,y in G.edges if E[(x,y)] in(e,me)]
    cc={v:i for i,s in enumerate(nx.connected_components(U)) for v in s}
    assert comp==2 and len({(cc[x],cc[y]) for x,y in src})==1
    if lat: assert lattice(G) and lattice(H)
    return len(st),rev//2
def quivers(B):
    seen={}; todo=[B]; n=len(B)
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    while todo:
        b=todo.pop(); t=tuple(map(tuple,b))
        if t in seen: continue
        seen[t]=1
        for k in range(n): todo.append(mut(b,I,k)[0])
    # one per isomorphism class
    import itertools; out={}
    for t in seen:
        key=min(tuple(tuple(t[p[i]][p[j]] for j in range(n)) for i in range(n)) for p in itertools.permutations(range(n)))
        out[key]=1
    return list(out)
def dyn(edges,n):
    B=[[0]*n for _ in range(n)]
    for i,j in edges: B[i][j]=1;B[j][i]=-1
    return B
for name,ed,n,lat in [("A3",[(0,1),(1,2)],3,1),("A4",[(0,1),(1,2),(2,3)],4,1),("D4",[(0,1),(0,2),(0,3)],4,1),("A5",[(0,1),(1,2),(2,3),(3,4)],5,1),("D5",[(0,1),(0,2),(0,3),(3,4)],5,0)]:
    qs=quivers(dyn(ed,n)); r=[test([list(x) for x in q],k,lat) for q in qs for k in range(n)]
    print(name,"quivers up to iso:",len(qs),"tests:",len(r),"seeds:",{x[0] for x in r},"crossing covers:",sorted({x[1] for x in r}),"all OK",flush=True)
