import itertools,sys
import automaton as a
from functools import lru_cache
def rejects(rho,bmax):
    """all rejected words by length b"""
    # rebuild step/acc
    ex,edge,worst=a.ex,a.edge,a.worst; first,last=1,rho%3
    st0=set()
    for p in range(3):
        for z in range(3):
            xw=ex(first,last,p,z)
            if max(xw)<=0 and edge(first,xw,worst(1,2)) and edge(last,xw,worst((rho-1)%3,rho%3)): st0.add((p,z,p,xw))
    @lru_cache(None)
    def step(S,l):
        T=set()
        for p,z,c,x in S:
            for d in range(3):
                y=ex(c,d,*[i for i in range(3) if i!=l])
                if d!=c and max(y)<=0 and edge(c,x,y): T.add((p,z,d,y))
        return frozenset(T)
    @lru_cache(None)
    def acc(S): return any(d==z and edge(z,x,ex(first,last,p,z)) for p,z,d,x in S)
    @lru_cache(None)
    def live(S,k): # some rejecting completion in exactly k letters
        return (not acc(S)) if k==0 else any(live(step(S,l),k-1) for l in range(3))
    out={}
    for b in range(3,bmax+1):
        if (b+rho)%3==0: continue
        res=[]
        def go(S,w):
            if not live(S,b-1-len(w)): return
            if len(w)==b-1: res.append(w); return
            for l in range(3): go(step(S,l),w+str(l))
        go(frozenset(st0),''); out[b]=res
    return out
if __name__=="__main__":
    for rho in range(3):
        for b,w in rejects(rho,17).items(): print('rho',rho,'b',b,'m',(b+rho)%3,len(w),w[:60])
