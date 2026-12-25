# Conj 6.21: e-positivity of (-1)^{n-1}M_G and of edge-deletion differences (connected, non-bridge edge)
import sys,subprocess,networkx as nx
from psi import psi,add
nmax=int(sys.argv[1])
def canon(gs):
    out=subprocess.run(['nauty-labelg','-q'],input='\n'.join(gs)+'\n',capture_output=True,text=True).stdout.split()
    return out
for n in range(3,nmax+1):
    gs=subprocess.run(['nauty-geng','-c','-q',str(n)],capture_output=True,text=True).stdout.split()
    cg=canon(gs); M={}
    for g,c in zip(gs,cg): M[c]=psi(nx.from_graph6_bytes(g.encode()))[-1]
    pairs=[];
    for g,c in zip(gs,cg):
        G=nx.from_graph6_bytes(g.encode())
        for e in list(G.edges):
            H=G.copy();H.remove_edge(*e)
            if nx.is_connected(H): pairs.append((c,nx.to_graph6_bytes(H,header=False).decode().strip()))
    ch=canon([p[1] for p in pairs]); S=set(zip([p[0] for p in pairs],ch)); b1=b2=0
    for c in M:
        if min(M[c].values())<0: b1+=1; print('NEG M',c,M[c])
    for c,h in S:
        d=dict(M[c]); add(d,M[h],-1)
        if d and min(d.values())<0:
            b2+=1
            if b2<4: print('NEG diff',c,h,d)
    print(n,len(M),'negM',b1,'pairs',len(S),'negdiff',b2,flush=True)
