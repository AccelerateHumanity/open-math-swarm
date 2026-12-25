import sys,random,itertools,time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
# bitmask adj lists
def info(adj):
    n=len(adj);full=(1<<n)-1
    par=lambda S:0
    # bipartite sets, connected dominating sets
    def bip(S):
        while S:
            s=S&-S;A=s;B=0;fr=s;side=0
            seen=s
            while fr:
                nb=0;f=fr
                while f:
                    l=f&-f;f^=l;nb|=adj[l.bit_length()-1]
                nb&=S
                if nb&(A if side==0 else B):return False
                new=nb&~seen
                if side==0:B|=new
                else:A|=new
                seen|=new;fr=new;side^=1
            S&=~seen
        return True
    def conn(S):
        s=S&-S;seen=s;fr=s
        while fr:
            nb=0;f=fr
            while f:
                l=f&-f;f^=l;nb|=adj[l.bit_length()-1]
            fr=nb&S&~seen;seen|=fr
        return seen==S
    masks=sorted(range(1,1<<n),key=lambda m:bin(m).count('1'))
    b=next(bin(m).count('1') for m in reversed(masks) if bip(m))
    root=[None]*n
    for m in masks:
        N=m
        for i in range(n):
            if m>>i&1:N|=adj[i]
        if N==full and conn(m):
            for i in range(n):
                if m>>i&1 and root[i] is None:root[i]=bin(m).count('1')
            if None not in root:break
    return b,min(root),max(root)
def dist(G):return dict(nx.all_pairs_shortest_path_length(G))
st=dict(n=0,hard=0,tight=0,r3tight=0)
def test(G):
    n=len(G);G=nx.convert_node_labels_to_integers(G)
    adj=[sum(1<<j for j in G[i]) for i in range(n)]
    d=dist(G);ecc=[max(d[i].values()) for i in range(n)];r=min(ecc)
    D2=max(sum(1 for j in range(n) if 0<d[i][j]<=2) for i in range(n))
    b,g,gr=info(adj);st['n']+=1
    assert gr<=b-1,("rooted lemma",list(G.edges))
    Ls=n-g if n>2 else 2
    assert Ls+b>=D2+2*((r+1)//2),("CONJ",list(G.edges))
    if g==b-1:st['tight']+=1; st['r3tight']+= r==3
    if r==3:
        for v in range(n):
            far=[x for x in range(n) if d[v][x]>=3]
            if len(far)!=1:continue
            st['hard']+=1;assert b>=6,("b6",list(G.edges))
            assert g<=b-2
if __name__=="__main__":
    for G in graph_atlas_g():
        if len(G)>=2 and nx.is_connected(G):test(G)
    print("atlas",st,flush=True)
    random.seed(int(sys.argv[1]));t=time.time()
    while time.time()-t<float(sys.argv[2]):
        n=random.choice([8,9,10,11])
        # planted: v, N1, N2, w
        p=random.randint(2,n-4);L1=range(1,1+p);L2=range(1+p,n-1);w=n-1
        G=nx.Graph([(0,i) for i in L1]);q=random.uniform(.05,.6);q2=random.uniform(.05,.6)
        for x in L2:G.add_edge(x,random.choice(L1))
        for S in(L1,L2):
            for e in itertools.combinations(S,2):
                if random.random()<q2:G.add_edge(*e)
        for x in L1:
            for y in L2:
                if random.random()<q*.5:G.add_edge(x,y)
        G.add_edge(w,random.choice(L2))
        for y in L2:
            if random.random()<q:G.add_edge(w,y)
        if nx.radius(G)<3:continue
        test(G)
    print("random",st)
