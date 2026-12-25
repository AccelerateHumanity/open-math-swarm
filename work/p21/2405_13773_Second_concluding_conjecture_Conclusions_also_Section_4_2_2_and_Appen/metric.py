# For points "n t : u,v u,v ..." on stdin decide by LP whether the half-integral point is optimal over P_BCR for a
# metric cost with all c>=1: need c metric, z>=0 on tight cuts, sum_{W entered by a} z_W <= c_a, "=" on the support.
import sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def solve(n,t,S):
    T=(1<<t)-1; E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}; m=len(E)
    ei=lambda i,j:E[min(i,j),max(i,j)]
    tight=[W for W in range(2,1<<n,2) if W&T and sum((W>>v&1) and not W>>u&1 for u,v in S)==2]
    Ar=[];Ac=[];Av=[];r=0; Er=[];Ec=[];Ev=[];q=0
    for i in range(n):
        for j in range(i+1,n):
            for k in range(n):
                if k not in(i,j):
                    for c,v in((ei(i,j),1),(ei(i,k),-1),(ei(k,j),-1)): Ar.append(r);Ac.append(c);Av.append(v)
                    r+=1
    SS=set(S)
    for i in range(n):
        for j in range(n):
            if i==j or j==0: continue
            cols=[(m+k,1) for k,W in enumerate(tight) if W>>j&1 and not W>>i&1]+[(ei(i,j),-1)]
            if (i,j) in SS:
                for c,v in cols: Er.append(q);Ec.append(c);Ev.append(v)
                q+=1
            else:
                for c,v in cols: Ar.append(r);Ac.append(c);Av.append(v)
                r+=1
    N=m+len(tight)
    return linprog(np.r_[np.ones(m),np.zeros(N-m)],A_ub=coo_matrix((Av,(Ar,Ac)),(r,N)),b_ub=np.zeros(r),A_eq=coo_matrix((Ev,(Er,Ec)),(q,N)),b_eq=np.zeros(q),bounds=[(1,None)]*m+[(0,None)]*(N-m),method='highs'),E,tight
if __name__=="__main__":
    seen=0;good=0
    for L in sys.stdin:
        h,b=L.split(':');n,t=map(int,h.split());S=[tuple(map(int,a.split(',')))for a in b.split()]
        res,E,tight=solve(n,t,S);seen+=1
        if res.status==0:
            good+=1;print("OPT",L.strip());print("  c",{e:round(res.x[i],4) for e,i in E.items()});print("  z",{W:round(res.x[len(E)+k],4) for k,W in enumerate(tight) if res.x[len(E)+k]>1e-9},flush=True)
    print("tested",seen,"metric-optimal",good)
