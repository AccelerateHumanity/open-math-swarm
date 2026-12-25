# independent check of every step of the proof of WOWII 177
import random, itertools, sys, collections
from networkx.generators.atlas import graph_atlas_g
import networkx as nx
st=collections.Counter()
def bits(m):
    while m:
        l=m&-m; yield l.bit_length()-1; m^=l
def comps(ad,S):
    out=[]
    while S:
        c=S&-S; fr=c
        while fr:
            nb=0
            for v in bits(fr): nb|=ad[v]
            fr=nb&S&~c; c|=fr
        out.append(c); S&=~c
    return out
def check(G):
    n=G.number_of_nodes(); idx={v:i for i,v in enumerate(G)}
    ad=[0]*n
    for u,v in G.edges(): ad[idx[u]]|=1<<idx[v]; ad[idx[v]]|=1<<idx[u]
    full=(1<<n)-1; deg=[a.bit_count() for a in ad]; sig=sorted(deg)[1]; s=sig-1
    conn=lambda S: len(comps(ad,S))<=1
    indep=[all(not ad[v]&S for v in bits(S)) for S in range(full+1)]
    alpha=max(S.bit_count() for S in range(full+1) if indep[S])
    def nb(S):
        r=0
        for v in bits(S): r|=ad[v]
        return r
    gam=min(D.bit_count() for D in range(1,full+1) if (nb(D)|D)==full and conn(D))
    Ls=n-gam if n>2 else 2
    I=[S for S in range(full+1) if indep[S]]
    bb=0
    for S in range(full+1):
        if S.bit_count()>bb:
            T=S
            while True:
                if indep[T] and indep[S&~T]: bb=S.bit_count();break
                if not T:break
                T=(T-1)&S
    assert Ls+bb>=2*alpha+sig,(G.edges()); st['graphs']+=1; st['equality']+=(Ls+bb==2*alpha+sig)
    if alpha<2: assert deg==[n-1]*n; return
    low=[v for v in range(n) if deg[v]<sig]; assert len(low)<=1
    v0s=low or range(n)
    for A in I:
        if A.bit_count()!=alpha: continue
        C=full&~A
        # Step 1 (greedy extension) at every level, then valid R of size s
        level=[0]
        for j in range(s):
            nxt=set()
            for R in level:
                e=[x for x in bits(C&~R) if conn(full&~R&~(1<<x))]
                assert e; nxt.update(R|1<<x for x in e)
            level=nxt
        info=[(len(comps(ad,C&~R)),R) for R in level]; k=max(i[0] for i in info)
        for kk,R in info:
            if kk!=k: continue
            M=C&~R; cs=comps(ad,M); assert M and all(ad[a]&M for a in bits(A))
            def connect(D,r):
                D0=D
                while not conn(D):
                    c=comps(ad,D)
                    a=next(a for a in bits(A&~D) if sum(1 for x in c if ad[a]&x)>=2); D|=1<<a
                assert (D&~D0).bit_count()<=r; return D
            ws=[w for w in bits(R) if not ad[w]&M]; T=0
            for c in cs: T|=c&-c
            for v0 in v0s:
                if not ws: st['step2']+=1; D=connect(M,k-1); TT=T
                else:
                    st['step3']+=1
                    good=[a for a in bits(A) if a!=v0 and all((ad[a]&c).bit_count()<=1 for c in cs)]
                    assert good
                    a=good[0]; m=(ad[a]&M).bit_count(); U=R&~ad[a]; assert m>=U.bit_count()+1
                    assert len(comps(ad,M|1<<a))==k-m+1
                    D=connect(M|1<<a,k-m)
                    for u in bits(U): D|=(ad[u]&A)&-(ad[u]&A)
                    TT=T|1<<ws[0]
                assert conn(D) and (nb(D)|D)==full and indep[TT] and not TT&A
                assert D.bit_count()+alpha+sig<=n+TT.bit_count()
for G in graph_atlas_g():
    if G.number_of_nodes()>=2 and nx.is_connected(G): check(G)
print('all connected n<=7',dict(st)); sys.stdout.flush()
random.seed(177)
import time; t=time.time()
while time.time()-t<240:
    n=random.randint(8,11); 
    if random.random()<.5: G=nx.gnp_random_graph(n,random.uniform(.2,.7),seed=random.randrange(10**9))
    else:
        # few-clique/bipartite-ish graphs with large alpha and large sigma
        a=random.randint(n//2,n-3); G=nx.empty_graph(n); p=random.uniform(.35,.9); q=random.uniform(0,.4)
        for u,v in itertools.combinations(range(n),2):
            if v>=a and random.random()<(p if u<a else q): G.add_edge(u,v)
    if nx.is_connected(G): check(G)
print('plus random n=8..11',dict(st))
