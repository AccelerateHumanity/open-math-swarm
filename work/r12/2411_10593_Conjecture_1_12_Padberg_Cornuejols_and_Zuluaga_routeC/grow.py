# reduced (no +-equal rows/cols) +-1 matrices B, all k-minors in {0,+-2^(k-1)}, grown from 4x3 / 3x4 by adding rows / columns
import itertools,sys
import networkx as nx
from collections import defaultdict
def good_with_new_row(B,r):
    # B tuple of rows; r new row; check all minors containing r. bareiss via dict expansion
    n=len(r); 
    # normalise minors by 2^(k-1): use pivot approach: minors of B stored on the fly
    m=MIN(B)
    new={}
    for (S,T),v in m.items():
        pass
    for k in range(1,min(len(B)+1,n)+1):
        for S in itertools.combinations(range(len(B)),k-1):
            for T in itertools.combinations(range(n),k):
                d=0
                for i,t in enumerate(T):
                    d+=(-1)**i*r[t]*m[(S,T[:i]+T[i+1:])]
                if d not in(0,2**(k-1),-2**(k-1)): return False
    return True
cache={}
def MIN(B):
    if B in cache:return cache[B]
    n=len(B[0]);m={((),()):1}
    for k in range(1,min(len(B),n)+1):
        for S in itertools.combinations(range(len(B)),k):
            for T in itertools.combinations(range(n),k):
                m[(S,T)]=sum((-1)**i*B[S[0]][t]*m[(S[1:],T[:i]+T[i+1:])] for i,t in enumerate(T))
    if len(cache)>50: cache.clear()
    cache[B]=m;return m
def tr(B):return tuple(zip(*B))
def canon(B):
    # canonical: over choice of base row & col normalise -> 0/1 bip matrix; use WL hash + iso in class
    # two-graph style: use double cover graph
    G=nx.Graph();n,r=len(B),len(B[0])
    for i in range(n):
        for s in(0,1):G.add_node(('r',i,s),c='r')
        G.add_edge(('r',i,0),('r',i,1))
    for j in range(r):
        for s in(0,1):G.add_node(('c',j,s),c='c')
        G.add_edge(('c',j,0),('c',j,1))
    for i in range(n):
        for j in range(r):
            for s in(0,1):G.add_edge(('r',i,s),('c',j,s if B[i][j]>0 else 1-s))
    return G
def addrows(B):
    r=len(B[0]);ex=set(B)|{tuple(-x for x in b) for b in B}
    for t in itertools.product((1,-1),repeat=r-1):
        v=(1,)+t
        if v not in ex and good_with_new_row(B,v): yield B+(v,)
class Store:
    def __init__(s):s.h=defaultdict(list);s.l=[]
    def add(s,B):
        G=canon(B);k=nx.weisfeiler_lehman_graph_hash(G,node_attr='c',iterations=3)
        for H in s.h[k]:
            if nx.is_isomorphic(G,H,node_match=lambda a,b:a['c']==b['c']):return False
        s.h[k].append(G);s.l.append(B);return True
if __name__=="__main__":
    F=tuple((1,)+t for t in itertools.product((1,-1),repeat=2))
    lev={(4,3):[F],(3,4):[tr(F)]}
    allB=dict(lev)
    for size in range(8,int(sys.argv[1])+1):
        st=defaultdict(Store)
        for (n,r),L in lev.items():
            for B in L:
                for X in addrows(B): st[(n+1,r)].add(X)
                for X in addrows(tr(B)): st[(n,r+1)].add(tr(X))
        lev={k:s.l for k,s in st.items() if s.l};allB.update(lev)
        print(size,{k:len(v) for k,v in sorted(lev.items())},flush=True)
    import pickle;pickle.dump(allB,open('/root/lab/tmp/pcz/B.pkl','wb'))
