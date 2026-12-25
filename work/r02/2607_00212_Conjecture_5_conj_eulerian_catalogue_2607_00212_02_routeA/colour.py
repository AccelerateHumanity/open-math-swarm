"""End-to-end: follows the proof to colour actual Eulerian graphs; result checked against the definition."""
import networkx as nx, random, itertools, sys
from automaton import ex,edge,worst
def cyc_colours(lab,rho):
    b=len(lab)+1; f,l=1,rho%3
    for a in range(3):
        for z in range(3):
            xw=ex(f,l,a,z)
            if max(xw)>0 or not(edge(f,xw,worst(1,2)) and edge(l,xw,worst((rho-1)%3,rho%3))): continue
            L=[{(a,xw):None}]
            for t in lab:
                T={}
                for (c,x) in L[-1]:
                    for d in range(3):
                        y=ex(c,d,*[i for i in range(3) if i!=t])
                        if d!=c and max(y)<=0 and edge(c,x,y): T.setdefault((d,y),(c,x))
                L.append(T)
            for (d,x) in L[-1]:
                if d==z and edge(z,x,xw):
                    out=[];k=(d,x)
                    for T in reversed(L): out.append(k[0]); k=T[k]
                    return out[::-1]
    return None
def colour(G,case):
    m=G.number_of_edges(); src=random.choice(list(G)); t=[u for u,_ in nx.eulerian_circuit(G,src)]
    E=lambda u,v:frozenset((u,v)); col={}
    def periodic(tr,zeros):       # closed trail tr (cyclic vertex list), step 0 at zeros
        c=1
        for i in range(len(tr)):
            if i: c=(c+(0 if tr[i] in zeros else 1))%3
            col[E(tr[i],tr[(i+1)%len(tr)])]=c
    two=[v for v in G if G.degree(v)==2]
    if m%3==0: case['m0']+=1; periodic(t,()); return col
    if m%3==1 and two: case['m1,deg2']+=1; Z=[random.choice(two)]
    elif m%3==2 and any(not G.has_edge(a,b) for a,b in itertools.combinations(two,2)):
        case['m2,two deg2']+=1; Z=random.choice([p for p in itertools.combinations(two,2) if not G.has_edge(*p)])
    else: Z=None
    if Z is not None:
        k=next(i for i in range(m) if t[i] not in Z); periodic(t[k:]+t[:k],Z); return col
    p=two[0] if two else None
    best=None                      # a minimal closed segment avoiding degree-2 vertices
    for i in range(m):
        seen={}
        for j in range(i,i+m):
            v=t[j%m]
            if G.degree(v)==2: break
            if v in seen:
                if seen[v]==i: best=(i,j)
                break
            seen[v]=j
        if best and random.random()<.3: break
    i,j=best; C=[t[x%m] for x in range(i,j)]; R=[t[x%m] for x in range(j,i+m)]
    b,r=len(C),len(R); assert C[0]==R[0] and b+r==m
    def attempt(C,R):
        rho=len(R)-(1 if p is not None else 0); col.clear(); periodic(R,(p,) if p is not None else ())
        lab=[]
        for v in C[1:]:
            q=R.index(v,1); lab.append(3-col[E(R[q-1],R[q])]-col[E(R[q],R[(q+1)%len(R)])])
        c=cyc_colours(lab,rho)
        if c is None: return False
        for x in range(len(C)): col[E(C[x],C[(x+1)%len(C)])]=c[x]
        return True
    if attempt(C,R): case['cycle b=%s'%(b if b<6 else '6+')]+=1; return col
    if b==4:
        q=R.index(C[1]); assert attempt(C[1:]+C[:1],R[q:]+R[:q]); case['b=4 rerooted']+=1; return col
    assert b==3 and r%3==2 and p is None
    pos=sorted((R.index(v),v) for v in C); g=[(pos[(k+1)%3][0]-pos[k][0])%r for k in range(3)]
    for k in range(3):
        if g[k]%3==1:
            q,v=pos[k]; h=C.index(v); assert attempt(C[h:]+C[:h],R[q:]+R[:q]); case['b=3 rerooted']+=1; return col
    col.clear()
    for k in range(3):
        e=1 if g[k]%3==2 else -1
        for s in range(g[k]): x=pos[k][0]+s; col[E(R[x%r],R[(x+1)%r])]=(k+e*s)%3
        col[E(pos[k][1],pos[(k+1)%3][1])]=(k+2)%3
    case['b=3 three arcs']+=1; return col
def check(G,col):
    assert len(col)==G.number_of_edges() and all(frozenset(e) in col for e in G.edges())
    for u,v in G.edges():
        n=[0]*3
        for f in list(G.edges(u))+list(G.edges(v)):
            if frozenset(f)!=frozenset((u,v)): n[col[frozenset(f)]]+=1
        assert 2*max(n)<=G.degree(u)+G.degree(v)-2,(list(G.edges()),col)
if __name__=="__main__":
    from collections import Counter
    case=Counter(); random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1); N=0
    def test(G,k=6):
        global N
        for _ in range(k): check(G,colour(G,case)); N+=1
    for G in nx.graph_atlas_g():
        if G.number_of_edges() and nx.is_connected(G) and all(d%2==0 for _,d in G.degree()): test(G,60)
    for it in range(int(sys.argv[1])):
        q=it%4
        if q<2: G=nx.random_regular_graph(4 if q else random.choice([4,6]),random.randint(7,25),seed=it)
        elif q==2:
            n=random.randint(5,12); G=nx.Graph(); G.add_nodes_from(range(n))
            for _ in range(random.randint(2,9)):
                c=random.sample(range(n),random.randint(3,n))
                for i in range(len(c)): (G.remove_edge if G.has_edge(c[i],c[i-1]) else G.add_edge)(c[i],c[i-1])
        else:                         # triangle-rich: line graphs of cubic graphs (4-regular), and tori
            G=nx.convert_node_labels_to_integers(nx.line_graph(nx.random_regular_graph(3,2*random.randint(3,10),seed=it)))
        if q<2 or q==3:
            for e in random.sample(list(G.edges()),random.choice([0,0,0,1,1,2])):
                x=G.number_of_nodes(); G.remove_edge(*e)
                y=x
                if random.random()<.3: y=x+1; G.add_edge(x,y)
                G.add_edge(e[0],x); G.add_edge(y,e[1])
        for S in nx.connected_components(G):
            if len(S)>2: test(G.subgraph(S).copy())
    print('graphs x tours coloured and checked:',N); print(dict(case))
