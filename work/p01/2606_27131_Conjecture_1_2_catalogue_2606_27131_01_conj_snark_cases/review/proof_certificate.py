# Writes proof_certificate.txt: hand-checkable data for "X is not 3-edge-colourable, every X-e is", plus search sizes and the order-34 completion.
import contextlib,io,itertools
with contextlib.redirect_stdout(io.StringIO()):
    src=open(__file__.replace('certificate','check')).read().split("M=matchings(X)")[0]
    exec(src)
f=open(__file__.replace('.py','.txt'),'w');n=0
s=lambda M:' '.join('%d-%d'%tuple(sorted(e)) for e in sorted(tuple(sorted(e)) for e in M))
f.write("Part 1. All matchings M of X with 12 edges whose uncovered vertex u has degree 2, each with an odd cycle of X-M.\n")
for M in sorted(matchings(X),key=lambda M:str(sorted(set(X)-{v for e in M for v in e}))):
    if len(M)!=12:continue
    u,=set(X)-{v for e in M for v in e};assert X.degree(u)==2
    R=X.copy();R.remove_edges_from(M)
    c=[c for c in nx.connected_components(R) if len(c)%2 and all(R.degree(v)==2 for v in c)]
    assert c;C=[a for a,_ in nx.find_cycle(R,min(c,key=len))];assert len(C)%2
    assert all(R.has_edge(C[i-1],C[i]) for i in range(len(C)))
    n+=1;f.write(f"{n}. u={u}  M: {s(M)}  odd cycle: {' '.join(map(str,C))}\n")
f.write("\nPart 2. For every edge e a partition of X-e into three matchings.\n")
for e in sorted(tuple(sorted(e)) for e in X.edges):
    K=X.copy();K.remove_edge(*e)
    M=next(M for M in matchings(K) if ok(K,M));R=K.copy();R.remove_edges_from(M)
    q=nx.bipartite.color(nx.line_graph(R));P=[M]+[[a for a in q if q[a]==t] for t in(0,1)]
    assert sum(map(len,P))==34 and all(len({v for a in p for v in a})==2*len(p) for p in P)
    f.write(f"e={e[0]}-{e[1]}: {s(P[0])} | {s(P[1])} | {s(P[2])}\n")
f.close();print('matchings',n)
# node counts of the two Lean cut searches and the colouring search
def lists(name): return re.findall(r'\(\[([\d, ]*)\], (true|false)\)',L.split('def '+name)[1].split('theorem')[0])[:25]
for name,B in(('vpre3',3),('vpre2',2)):
    P=[([int(t) for t in a.split(',') if t.strip()],b=='true') for a,b in lists(name)];cnt=0
    def go(i,l,c):
        global cnt
        cnt+=1
        if i==25:return
        for b in(1,0):
            if b and P[i][1]:continue
            c2=c+sum(l[j]!=b for j in P[i][0])
            if c2<=B:go(i+1,[b]+l,c2)
    go(0,[],0);print(name,'nodes',cnt)
cnt=0
def ce(i,l):
    global cnt
    cnt+=1
    if i==35:raise SystemExit('colourable')
    for c in range(3):
        if all(l[j]!=c for j in range(i) if sh(i,j)):ce(i+1,l+[c])
ce(0,[]);print('edge search nodes',cnt)
d=[v for v in Y if Y.degree(v)==2]
def done():
  for T in itertools.combinations(d,3):
    a,b,c,e=[v for v in d if v not in T]
    for P in(((a,b),(c,e)),((a,c),(b,e)),((a,e),(b,c))):
        H=Y.copy();H.add_edges_from((33,t) for t in T)
        if any(H.has_edge(*p) for p in P):continue
        H.add_edges_from(P)
        if nx.girth(H)<4 or nx.edge_connectivity(H)<3:continue
        bad=False
        HE=list(H.edges)
        for x,y in itertools.combinations(HE,2):
            K=H.copy();K.remove_edges_from((x,y))
            if any(len(set(z)&set(x)&set(y))==0 for z in nx.bridges(K)):bad=True;break
        if not bad:print('S34 new vertex to',T,'edges',P,flush=True);cuts(H);return
done()
