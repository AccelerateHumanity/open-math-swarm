import sys, itertools, numpy as np, networkx as nx
from scipy.optimize import linprog
from collections import Counter
def lpval(G):
    n=G.number_of_nodes(); E=list(G.edges()); m=len(E)
    A=[];b=[]
    for r in range(2,n+1):
        for U in itertools.combinations(range(n),r):
            Us=set(U); row=[1 if (u in Us and v in Us) else 0 for u,v in E]
            if sum(row)>0:
                A.append(row); b.append(r-1)
    for v in range(n):
        A.append([1 if v in e else 0 for e in E]); b.append(2)
    res=linprog(-np.ones(m),A_ub=np.array(A),b_ub=np.array(b),bounds=(0,None),method='highs')
    return -res.fun, res.x, E
if __name__=='__main__':
    c=Counter(); out=[]
    for line in open(sys.argv[1]):
        G=nx.from_graph6_bytes(line.strip().encode())
        v,x,E=lpval(G); n=G.number_of_nodes()
        c[round(v-n,6)]+=1
        if v>n-1.4: print("HIGH",line.strip(),v,flush=True)
    print(c)
