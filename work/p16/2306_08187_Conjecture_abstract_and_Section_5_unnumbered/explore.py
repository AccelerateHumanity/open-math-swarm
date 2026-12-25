# max of F(w)=lambda_2 * sum 1/lambda_j: all weights versus automorphism-invariant weights
import numpy as np, networkx as nx, sys
from scipy.optimize import minimize
from networkx.algorithms.isomorphism import GraphMatcher
from networkx.generators.atlas import graph_atlas_g
rng=np.random.default_rng(1)
def orbits(G):
    E=[tuple(sorted(e)) for e in G.edges]; p={e:e for e in E}
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for m in GraphMatcher(G,G).isomorphisms_iter():
        for e in E: p[f(e)]=f(tuple(sorted((m[e[0]],m[e[1]]))))
    reps=sorted(set(f(e) for e in E)); return E,[reps.index(f(e)) for e in E]
def F(w,B):
    l=np.linalg.eigvalsh((B*w)@B.T)
    return l[1]*np.sum(1/l[1:])
def best(B,idx,k,tr):
    b=(-1,None)
    for t in range(tr):
        x=rng.normal(size=k)*(0 if t==0 else 1)
        for _ in range(4):
            r=minimize(lambda y:-F(np.exp(np.clip(y[idx]-y.max(),-12,0)),B),x,method='Nelder-Mead',options=dict(maxiter=600*k,xatol=1e-9,fatol=1e-12,adaptive=True)); x=r.x
        if -r.fun>b[0]: b=(-r.fun,np.exp(np.clip(x-x.max(),-12,0)))
    return b
def run(G,name,tr=5):
    G=nx.convert_node_labels_to_integers(G); E,o=orbits(G); n=len(G)
    B=np.zeros((n,len(E)))
    for i,(u,v) in enumerate(E): B[u,i]=1;B[v,i]=-1
    o=np.array(o); a=best(B,np.arange(len(E)),len(E),tr); s=best(B,o,o.max()+1,tr)
    if o.max()+1==len(E): a=max(a,s,key=lambda z:z[0]); s=a
    print(name,'n',n,'m',len(E),'orb',o.max()+1,'all %.5f inv %.5f'%(a[0],s[0]),'***' if a[0]>s[0]+1e-4 else '',E,np.round(a[1],4),flush=True)
if sys.argv[1]=='small':
    for i,G in enumerate(graph_atlas_g()):
        if 3<=len(G)<=5 and nx.is_connected(G): run(G,'atlas%d'%i,4)
else:
    for n in range(3,9):
        for i,T in enumerate(nx.nonisomorphic_trees(n)): run(T,'tree%d.%d'%(n,i),3)
