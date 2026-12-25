import numpy as np, itertools, sys
from scipy.optimize import minimize
import networkx as nx
rng=np.random.default_rng(1)
def KL(p,A,it=300):
    # min KL(m||pp) marginals p, support A(allowed); Sinkhorn sym
    k=len(p); s=p>1e-12
    y=p.copy()
    for _ in range(it):
        Ay=A@y; y=np.where(s,np.sqrt(np.maximum(y*p/np.maximum(Ay,1e-300),0)),0)
    # m=y_i A y_j
    return float(np.sum(p[s]*np.log(y[s]))*2-2*np.sum(p[s]*np.log(p[s]))) - np.log(y@A@y)
def Hn(p): q=p[p>1e-12]; return -float(np.sum(q*np.log(q)))
def thresh(A,w,trials=60,verbose=False):
    """sup_p H(p)/D(p) = critical d/2 """
    k=len(w)
    def val(p): 
        D=KL(p,A); return Hn(p)/max(D,1e-9)
    best=(0,None)
    def proj(z):
        lo,hi=z.min()-1,z.max()+1
        for _ in range(60):
            t=(lo+hi)/2
            if np.clip(z-t,0,w).sum()>1: lo=t
            else: hi=t
        return np.clip(z-hi,0,w)
    for t in range(trials):
        p=proj(rng.normal(size=k)*rng.choice([.1,.3,1])*w.max()*3); v=val(p); s=.1
        while s>1e-4:
            imp=False
            for _ in range(12*k):
                q=proj(p+s*rng.normal(size=k)*(rng.random(k)<.6)); u=val(q)
                if u>v+1e-7: p,v,imp=q,u,True
            if not imp: s/=2
        if v>best[0]: best=(v,p)
    return best
def allowed(G): return 1-nx.to_numpy_array(G)
if __name__=="__main__":
    np.set_printoptions(precision=3,suppress=True)
    C5=nx.cycle_graph(5)
    def andr(k): n=3*k-1; return nx.circulant_graph(n,list(range(k,n//2+1)))
    cleb=nx.Graph(); 
    for a in range(16):
        for b in [1,2,4,8,15]: cleb.add_edge(a,a^b)
    for name,G,t in [("C5",C5,30),("A8",andr(3),20),("A11",andr(4),12),("Petersen",nx.petersen_graph(),12),("C7",nx.cycle_graph(7),10),("Groetzsch",nx.mycielski_graph(4),10),("Clebsch",cleb,8)]:
        k=len(G); w=np.full(k,2/k)
        v,p=thresh(allowed(G),w,t); print(name,"critical d/2 =",round(v,4),p,"Q",1-p@allowed(G)@p,flush=True)
