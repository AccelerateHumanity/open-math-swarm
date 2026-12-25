"""Brute force over all trees with n<=N vertices: (1) compares the DP values, (2) tests on every maximiser the
lemmas of writeup.md, (3) tests the three exact change-of-W formulas on random trees."""
import sys,subprocess,random,networkx as nx
N=int(sys.argv[1]);exe=sys.argv[2]
W=lambda T:sum(sum(d.values()) for _,d in nx.all_pairs_shortest_path_length(T))//2
def rooted(T):
    C=nx.center(T);par={};dep={c:0 for c in C};order=list(C)
    for c in C: par[c]=None
    for x in order:
        for y in T[x]:
            if y not in dep: dep[y]=dep[x]+1;par[y]=x;order.append(y)
    ch={x:[] for x in T};size={x:1 for x in T}
    for x in reversed(order):
        if par[x] is not None: ch[par[x]].append(x);size[par[x]]+=size[x]
    return C,par,dep,ch,size
def D(T,v): return sum(nx.single_source_shortest_path_length(T,v).values())
dp={}
for l in subprocess.run([exe,"3",str(N),"1","p"],capture_output=True,text=True).stdout.split("\n"):
    f=l.split()
    if f and f[0]=="max": dp[int(f[1]),int(f[2])]=(int(f[3]),int(f[4]))
nm=0
for n in range(4,N+1):
    best={};heavy={}
    for T in nx.nonisomorphic_trees(n):
        d=nx.diameter(T);w=W(T)
        if w>best.get(d,(0,))[0]: best[d]=(w,[T])
        elif w==best[d][0]: best[d][1].append(T)
        ds={v:D(T,v) for v in T};m=min(ds.values())
        if all(ds[c]>m for c in nx.center(T)): heavy[d]=max(heavy.get(d,-1),w)
    for d,(w,Ts) in best.items():
        assert dp[n,d]==(w,heavy.get(d,-1)),(n,d,w,heavy.get(d),dp[n,d])
        if d<2: continue
        for T in Ts:
            nm+=1
            C,par,dep,ch,size=rooted(T);h=d//2
            assert all(dep[x]==h for x in T if not ch[x])            # Lemma 1
            for x in T:
                for a in ch[x]:
                    for b in ch[x]: assert size[b]==size[a] or size[b]<=2*size[a]-1 or size[b]<size[a]  # Lemma 2
    print(n,"ok",flush=True)
print("maximisers tested",nm)
random.seed(1);cnt=[0,0,0]
for _ in range(3000):
    n=random.randint(6,25);T=nx.random_labeled_tree(n,seed=random.randrange(10**9));w=W(T)
    C,par,dep,ch,size=rooted(T)
    leaf=[x for x in T if not ch[x]]
    def tau(v,p):
        s=0
        while v!=p: s+=size[v];v=par[v]
        return s
    # split formula
    P=[x for x in T if len(ch[x])>=2 and par[x] is not None]
    if P:
        p=random.choice(P);K=ch[p][:];random.shuffle(K);i=random.randint(1,len(K)-1);S,R=K[:i],K[i:]
        v=random.choice([l for l in leaf if any(nx.has_path(nx.restricted_view(T,[p],[]),l,a) for a in S)])
        G=T.copy();G.remove_node(v);G.add_edge("new",par[p])
        for a in S:
            if a!=v: G.remove_edge(p,a);G.add_edge("new",a)
        L=dep[v]-dep[p];s=sum(size[a] for a in S);r=sum(size[a] for a in R)
        assert W(G)-w==2*s*(r+1)-L*(n+1)+2*tau(v,p);cnt[0]+=1
        # merge formula
        a,b=ch[p][:2]
        ys=[l for l in leaf if l!=a and nx.has_path(nx.restricted_view(T,[p],[]),l,a)]
        if ys:
            y=random.choice(ys);G=nx.contracted_nodes(T,a,b,self_loops=False,copy=True);G=nx.Graph(G.edges());G.add_edge("new",par[y])
            L1=dep[y]-dep[a]
            assert W(G)-w==L1*(n-1)-2*tau(y,a)+2-2*size[a]*size[b];cnt[1]+=1
    v,y=random.sample(leaf,2)
    if par[v]!=par[y] and par[y]!=v and len(ch[par[v]])>1:
        G=T.copy();G.remove_node(v);G.add_edge("new",par[y])
        assert W(G)-w==D(T,y)+2-nx.shortest_path_length(T,v,y)-D(T,v);cnt[2]+=1
print("formulas tested",cnt)
