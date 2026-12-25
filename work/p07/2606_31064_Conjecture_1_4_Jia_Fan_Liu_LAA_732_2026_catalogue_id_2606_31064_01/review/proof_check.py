"""Independent recheck, directly from the definitions (LP for factors, every independent set)."""
import itertools, numpy as np, networkx as nx, sympy as sp
from scipy.optimize import linprog
from networkx.generators.atlas import graph_atlas_g
def lam(G): return max(np.linalg.eigvalsh(nx.to_numpy_array(G)))
def Hx(r,p,q):
    N=r+p+q+1; G=nx.complete_graph(N)
    G.remove_edges_from(itertools.combinations(range(r),2))
    G.remove_edges_from((i,N-1) for i in range(r+p,r+p+q)); return G
def Gs(r,s,k):
    N=r+2*s+1+k; G=nx.complete_graph(N)
    T=range(r+s,r+2*s+1); G.remove_edges_from(itertools.combinations(range(r),2))
    G.remove_edges_from(itertools.combinations(T,2)); G.remove_edges_from(itertools.product(T,range(r+2*s+1,N))); return G
def factor(G,a,b):
    V=list(G); E=list(G.edges())
    if not E: return False
    A=np.array([[float(v in e) for e in E] for v in V])
    return linprog(np.zeros(len(E)),A_ub=np.vstack([A,-A]),b_ub=[b]*len(V)+[-a]*len(V),bounds=(0,1),method='highs').status==0
def critical(G,a,b,r):
    for I in itertools.combinations(G,r):
        if G.subgraph(I).number_of_edges()==0 and not factor(G.subgraph(set(G)-set(I)),a,b): return False
    return True
# 1. exact check of the Lean case
x=sp.symbols('x')
D=nx.Graph([(0,1),(0,2),(0,3),(1,2),(1,3)]); P=Hx(1,0,2)
for n,G in(('diamond',D),('paw',P)):
    M=sp.Matrix(nx.to_numpy_array(G,nodelist=sorted(G)).astype(int)); f=M.charpoly(x).as_expr()
    print(n,sorted(d for _,d in G.degree()),sp.factor(f),lam(G),'real roots >5/2:',sp.Poly(f,x).count_roots(sp.Rational(5,2),None))
print('iso',nx.is_isomorphic(D,P),'diamond critical',critical(D,1,1,1))
# 2. exhaustive over all graphs on n<=7 vertices, all admissible a<=b,r
tot=0
for G in graph_atlas_g():
    n=len(G)
    if n<3: continue
    l=lam(G)
    for r in range(1,n-1):
        for a in range(1,n-r):
            H=Hx(r,a-1,n-a-r)
            if l<lam(H)-1e-9 or nx.is_isomorphic(G,H): continue
            for b in range(a,max(a,n-1)+1):
                tot+=1
                if not critical(G,a,b,r): print('CE n',n,'r',r,'a',a,'b',b,sorted(G.edges()),l,lam(H))
print('cases',tot)
# 3. Theorem 2 of the write-up
bad=set()
for r in list(range(1,16))+[50,200]:
    for m in range(2,31):
        L=lam(Hx(r,0,m-1))
        for s in range(1,(m-1)//2+1):
            if lam(Gs(r,s,m-2*s-1))>=L-1e-10: bad.add((m,s))
print('a=b=1: (n-r,s) where G_s beats H for some r:',bad)
for r in range(1,16):
    assert lam(Gs(r,1,0))>lam(Hx(r,0,2))+1e-9 and lam(Gs(r,2,0))>lam(Hx(r,0,4))+1e-9
