# Independent recheck; colourability is tested through matchings M covering all degree-3 vertices with G-M free of odd cycles.
import re,subprocess,os
import networkx as nx
here=os.path.dirname(os.path.abspath(__file__));up=os.path.dirname(here)
w=open(up+'/writeup.md').read();L=open(up+'/solution.lean').read()
bl=[re.findall(r'(\d+)-(\d+)',b) for b in re.findall(r'(?:^    [\d\- ]+\n)+',w,re.M)]
def G_(E):
    G=nx.Graph();G.add_edges_from((int(a),int(b)) for a,b in E);return G
X,Y=[G_(b) for b in bl]
arr=lambda n:[int(t) for t in re.findall(r'\d+',re.search(r'def '+n+r' [^\[]*\[(.*?)\]',L,re.S).group(1))]
eu,ev,mask,col4,cols=map(arr,['eu','ev','mask','col4','cols'])
XL=G_(zip(eu,ev))
assert all((mask[a]>>b&1)==XL.has_edge(a,b) for a in range(25) for b in range(25))
print('Lean graph iso to write-up graph:',nx.is_isomorphic(X,XL),X.order(),X.size())
E=list(zip(eu,ev));sh=lambda i,j:i!=j and set(E[i])&set(E[j])
assert all(col4[i]!=col4[j] for i in range(35) for j in range(35) if sh(i,j))
for e in range(35):
    c=[cols[e]//4**i%4 for i in range(35)];assert max(c[i] for i in range(35) if i!=e)<=2
    assert all(c[i]!=c[j] for i in range(35) for j in range(35) if e not in(i,j) and sh(i,j))
print('Lean colourings of X (4) and of every X-e (3) verified')
def matchings(G):
    """all matchings covering every degree-3 vertex"""
    d3={v for v in G if G.degree(v)==3};out=[]
    def go(M,used,banned):
        r=[v for v in d3 if v not in used]
        if not r:
            f=[e for e in map(lambda e:tuple(sorted(e)),G.edges) if e not in banned and not set(e)&used]
            # extend by any matching on the remaining degree-2 vertices
            def ext(i,M,u):
                if i==len(f):out.append(M);return
                ext(i+1,M,u)
                if not set(f[i])&u:ext(i+1,M+[f[i]],u|set(f[i]))
            ext(0,M,used);return
        v=min(r,key=lambda v:sum(x not in used for x in G[v]))
        for x in G[v]:
            if x not in used:go(M+[tuple(sorted((v,x)))],used|{v,x},banned)
    go([],frozenset(),frozenset());return out
def ok(G,M):
    R=G.copy();R.remove_edges_from(M);return nx.is_bipartite(R)
def class1(G):
    return any(ok(G,M) for M in matchings(G))
def cr(G):
    if class1(G):return False
    for e in list(G.edges):
        K=G.copy();K.remove_edge(*e)
        if not class1(K):return False
    return True
def cuts(G):
    ix={v:i for i,v in enumerate(G)}
    s=f"{G.order()} {G.size()}\n"+'\n'.join(f"{ix[a]} {ix[b]}" for a,b in G.edges)
    print(subprocess.run(['/root/lab/tmp/proof_cuts'],input=s,capture_output=True,text=True).stdout,flush=True)
M=matchings(X);d2=[v for v in X if X.degree(v)==2]
print('X: matchings covering the degree-3 vertices',len(M),'; with bipartite rest',sum(ok(X,m) for m in M),'; missing exactly one vertex',sum(len(m)==12 for m in M))
for v in d2:print('  missing only',v,sum(len(m)==12 and all(v not in e for e in m) for m in M))
print('X critical:',nx.is_connected(X),max(d for _,d in X.degree()),cr(X),'girth',nx.girth(X),'deg2',sorted(d2));cuts(X)
S=X.copy();S.add_edge(21,24);S.add_edges_from((25,v) for v in(8,9,19))
print('S26 cubic',all(d==3 for _,d in S.degree()),'class2',not class1(S),'girth',nx.girth(S));cuts(S)
print('Y33',Y.order(),Y.size(),'deg2',sorted(v for v in Y if Y.degree(v)==2),'girth',nx.girth(Y),'connected',nx.is_connected(Y),max(d for _,d in Y.degree()),'critical',cr(Y),flush=True);cuts(Y)
