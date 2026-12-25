# Exhaustive check: largest (star + vertex-disjoint matching) in a graph.
import random
from functools import lru_cache
from math import comb
def best(n, edges):
    adj=[0]*n
    for u,v in edges: adj[u]|=1<<v; adj[v]|=1<<u
    @lru_cache(None)
    def mm(mask):                       # maximum matching inside mask
        if not mask: return 0
        v=(mask&-mask).bit_length()-1; r=mask&~(1<<v); b=mm(r); x=adj[v]&r
        while x:
            w=x&-x; b=max(b,1+mm(r&~w)); x&=~w
        return b
    full=(1<<n)-1; ans=mm(full)
    for c in range(n):
        s=adj[c]                        # every leaf set, submask enumeration
        while True:
            ans=max(ans,bin(s).count("1")+mm(full&~s&~(1<<c)))
            if s==0: break
            s=(s-1)&adj[c]
    return ans
if __name__=="__main__":
    random.seed(1)
    for m in range(5,9):
        a=m-1; K=[(i,a+j) for i in range(a) for j in range(a)]
        assert comb(m+1,2)<=len(K)
        r=[best(2*a,random.sample(K,comb(m+1,2))) for _ in range(20)]
        assert max(r)<=a
        print("m",m,"edges",comb(m+1,2),"of K_{%d,%d}: largest star+matching over 20 random graphs"%(a,a),max(r),"< m")
    # the first family (from the initial idea): parts of size 5 plus 3 edges, n=15
    n=15; E=[(u,v) for u in range(n) for v in range(u) if u//5!=v//5]+[(0,1),(5,6),(10,11)]
    print("n=15 multipartite: edges",len(E),"m 12, largest",best(n,E))
