# For each graph (graph6 per line): solve LP_{G,Q} numerically (HiGHS), then build an
# exact rational dual certificate and verify exactly that LP_{G,Q} <= certified bound < n-1.
# Dual: minimize sum_U y_U(|U|-1) + 2 sum_v z_v, s.t. for each edge e=uv:
#   sum_{U contains u,v} y_U + z_u + z_v >= 1, y,z >= 0.   (weak duality gives LP <= dual value)
import sys, itertools, numpy as np, networkx as nx
from fractions import Fraction as F
from scipy.optimize import linprog
from collections import Counter
def solve(G):
    n=G.number_of_nodes(); E=list(G.edges()); m=len(E)
    nb=[0]*n
    for u,v in E: nb[u]|=1<<v; nb[v]|=1<<u
    def conn(mask):
        s=mask&-mask; seen=s; fr=s
        while fr:
            b=fr&-fr; fr^=b; v=b.bit_length()-1; new=nb[v]&mask&~seen; seen|=new; fr|=new
        return seen==mask
    rows=[];b=[];sets=[]
    for mask in range(1,1<<n):
        r=bin(mask).count('1')
        if r>=2 and conn(mask):
            rows.append([1 if (mask>>u&1 and mask>>v&1) else 0 for u,v in E]); b.append(r-1); sets.append(mask)
    for v in range(n):
        rows.append([1 if v in e else 0 for e in E]); b.append(2); sets.append(('v',v))
    res=linprog(-np.ones(m),A_ub=np.array(rows),b_ub=np.array(b),bounds=(0,None),method='highs')
    val=-res.fun; dual=-res.ineqlin.marginals
    # exact certificate
    y=[max(F(0),F(float(d)).limit_denominator(24)) for d in dual]
    cov=[F(0)]*m; zplus=[F(0)]*n
    for k,(s,yk) in enumerate(zip(sets,y)):
        if yk==0: continue
        for j,(u,v) in enumerate(E):
            if (isinstance(s,tuple) and v==s[1] or isinstance(s,tuple) and u==s[1]) or (not isinstance(s,tuple) and s>>u&1 and s>>v&1):
                cov[j]+=yk
    for j,(u,v) in enumerate(E):
        if cov[j]<1: zplus[u]+=1-cov[j]
    obj=sum(yk*bk for yk,bk in zip(y,b))+2*sum(zplus)
    return val,obj
if __name__=='__main__':
    c=Counter(); bad=0
    for line in open(sys.argv[1]):
        G=nx.from_graph6_bytes(line.strip().encode()); n=G.number_of_nodes()
        val,obj=solve(G)
        c[(round(val-n,4),str(obj-n))]+=1
        if not obj<n-1: bad+=1; print("NOCERT",line.strip(),val,obj,flush=True)
    print("n",n,"graphs",sum(c.values()),"no exact certificate:",bad)
    print(sorted(c.items()))
