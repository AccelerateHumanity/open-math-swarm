"""Runs the argument of the proof as an algorithm on random weights, builds the model explicitly,
and checks it directly on the inflated graph; chi(G)=|V|-nu(complement) since alpha(G)<=2."""
import sys,random,io,contextlib
import networkx as nx
with contextlib.redirect_stdout(io.StringIO()):
    exec(open(__file__.replace('proof_end_to_end','proof_tree_check')).read())
TREE=parse('T24')
R={4:list(range(16)),6:tabs['r6'],9:tabs['r9'],12:tabs['r12'],13:tabs['r13']}
used={'clique':0,'five':0,'tree':0,'augment':0}; leaves=set()
def step(c):
    """('cl',L) or ('mt',[(a,b,m)])"""
    g=min(aut,key=lambda g:sum(c[g[x]] for x in S))
    if sum(c[g[x]] for x in S)>0:
        used['five']+=1
        return 'mt',[(g[s],g[t],c[g[s]]) for s,t in((0,14),(1,2),(3,5),(7,11),(15,8))]
    k=max(R,key=lambda i:c[g[i]]); h=[g[R[k][x]] for x in V]
    if c[h[12]]>c[h[6]]: h=[h[tabs['r4'][x]] for x in V]
    v=[1]+[c[h[u]] for u in U]; t=TREE; path=''
    while t[0]=='.sp':
        b=sum(p*q for p,q in zip(form(t[1]),v))>=0; path+='10'[not b]; t=t[2] if b else t[3]
    leaves.add(path)
    if t[0]=='.cl': used['clique']+=1; return 'cl',[h[x] for x in t[1]]
    used['tree']+=1
    return 'mt',[(h[a],h[b],sum(p*q for p,q in zip(form(m),v))) for a,b,m,_ in t[1]]
def half(X):
    """X: list of (type,index); model inside X of size >= |X|/2"""
    X=set(X); B=[]
    while X:
        bag={z:[p for p in X if p[0]==z] for z in V}
        k,D=step([len(bag[z]) for z in V])
        if k=='cl': return B+[(p,) for z in set(D) for p in bag[z]]
        assert sum(m for *_,m in D)>0
        for a,b,m in D:
            assert m>=0
            for _ in range(m):
                e=(bag[a].pop(),bag[b].pop()); B.append(e); X-=set(e)
    return B
gadj=lambda p,q:p!=q and not ADJ(p[0],q[0])
def valid(B):
    a=[p for b in B for p in b]
    return len(set(a))==len(a) and all(len(b)==1 or gadj(*b) for b in B) and all(any(gadj(p,q) for p in b for q in d) for b,d in itertools.combinations(B,2))
def solve(c):
    P=[(z,i) for z in V for i in range(c[z])]; N=len(P)
    H=nx.Graph(); H.add_nodes_from(P); H.add_edges_from((p,q) for p,q in itertools.combinations(P,2) if ADJ(p[0],q[0]))
    chi=N-len(nx.max_weight_matching(H,maxcardinality=True))
    B=half(P); assert valid(B) and 2*len(B)>=N
    while len(B)<chi:
        used['augment']+=1; h=len(B); d=2*h-N; F=H.copy()
        for j in range(d): F.add_node(('*',j)); F.add_edges_from((('*',j),p) for p in list(F) if p!=('*',j))
        nu=len(nx.max_weight_matching(F,maxcardinality=True)); assert 2*nu<2*h
        D=[]
        for x in F:                      # Gallai-Edmonds: x missed by some maximum matching
            K=F.copy(); K.remove_node(x)
            if len(nx.max_weight_matching(K,maxcardinality=True))==nu: D.append(x)
        T=set().union(*(F[x] for x in D))-set(D)
        K=F.copy(); K.remove_nodes_from(T); comps=list(nx.connected_components(K))
        assert sum(len(k)%2 for k in comps)>len(T) and all(('*',j) in T for j in range(d))
        B=[b for k in comps for b in half(k)]
        assert valid(B) and len(B)>h
    assert len(B)>=chi
    return N
random.seed(int(sys.argv[2])); big=0
for it in range(int(sys.argv[3])):
    mode=it%4; k=random.randint(3,16)
    if mode==0: c=[random.randint(0,3) for _ in V]
    else:
        sup=set(random.sample(range(16),k)) if mode==1 else set(U)
        w=[1,2,3,5,8] if mode<3 else [0,0,1,4,9]
        c=[random.choice(w) if z in sup else 0 for z in V]
    if mode==3 and it%8==3:   # one heavy bag plus noise: chi > |V|/2
        z=random.randrange(16); c=[random.randint(0,2) for _ in V]; c[z]+=20
    big=max(big,solve(c))
print('all ok',sys.argv[3],'weightings; max |V|',big,used,'distinct tree leaves reached',len(leaves))
# tree step alone, larger weights
for it in range(20000):
    top=random.choice([1,2,5,30,1000]); c=[0 if z in S or random.random()<random.choice([0,.3]) else random.randint(0,top) for z in V]
    k,D=step(c)
    if k=='cl': assert not any(ADJ(x,y) for x in D for y in D) and 2*sum(c[x] for x in set(D))>=sum(c)
    else:
        L=[0]*16
        for a,b,m in D: assert m>=0 and a!=b and not ADJ(a,b); L[a]+=m; L[b]+=m
        assert sum(L)>0 and all(l<=q for l,q in zip(L,c)) and all(L[z]==c[z] for a,b,m in D for z in nb[a]&nb[b])
print('20000 weight vectors: step ok; distinct leaves reached in total',len(leaves))
