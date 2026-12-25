# rejected words over {0,1,2,?,*}: ? = label unknown (worst case), * = label we may choose. rho = d-b, rho+b = 1 mod 3
import itertools
from functools import lru_cache
import automaton as a
ex,edge,worst=a.ex,a.edge,a.worst
def run(rho,bmax,alph='012?*',rootjoker=False):
    first,last=1,rho%3; st0=set()
    for p in range(3):
        for z in range(3):
            for J in ((0,1,2) if rootjoker else (None,)):
                xw=ex(first,last,p,z)
                if J is not None: xw=tuple(xw[i]-(i==J) for i in range(3))
                if max(xw)<=0 and edge(first,xw,worst(1,2)) and edge(last,xw,worst((rho-1)%3,rho%3)): st0.add((p,z,p,xw))
    @lru_cache(None)
    def step(S,l):
        T=set()
        for p,z,c,x in S:
            for d in range(3):
                if d==c: continue
                for L in ('012' if l=='*' else l):
                    y=worst(c,d) if L=='?' else ex(c,d,*[i for i in range(3) if i!=int(L)])
                    if max(y)<=0 and edge(c,x,y): T.add((p,z,d,y,xw) if 0 else (p,z,d,y,x0(S)) if 0 else (p,z,d,y))
        return frozenset(T)
    # xw depends on the joker choice at root: keep it simple, only without root joker
    def acc(S): return any(d==z and edge(z,x,ex(first,last,p,z)) for p,z,d,x in S)
    @lru_cache(None)
    def live(S,k,st): 
        return (not acc(S)) if k==0 and st else (False if k==0 else any(live(step(S,l),k-1,st or l=='*') for l in alph if not(st and l=='*')))
    out={}
    for b in range(3,bmax+1):
        if (b+rho)%3!=1: continue
        res=[]
        def go(S,w):
            if not live(S,b-1-len(w),'*' in w): return
            if len(w)==b-1: res.append(w); return
            for l in alph:
                if l=='*' and '*' in w: continue
                go(step(S,l),w+l)
        go(frozenset(st0),''); out[b]=res
    return out
for rho in range(3):
    for b,w in run(rho,14).items():
        w2=[x for x in w if '?*' not in x and '*?' not in x and '??' not in x]
        w3=[x for x in w if '?' not in x]
        print(rho,b,len(w),'no adjacent jokers:',len(w2),w2[:30],'single joker:',len(w3),w3[:30],flush=True)
