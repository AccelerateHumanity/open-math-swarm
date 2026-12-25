# words over {0,1,2,T,U}: T = vertex of one peeled triangle (labels ours, pairwise distinct, <=3 of them),
# U = vertex of a second peeled triangle likewise ; ? = others, worst case.   no two of T,U,? adjacent
import itertools
from functools import lru_cache
import automaton as a
ex,edge,worst=a.ex,a.edge,a.worst
def run(rho,bmax,alph,tot=1):
    first,last=1,rho%3; st0=set()
    for p in range(3):
        for z in range(3):
            xw=ex(first,last,p,z)
            if max(xw)<=0 and edge(first,xw,worst(1,2)) and edge(last,xw,worst((rho-1)%3,rho%3)): st0.add((p,z,p,xw,(),()))
    @lru_cache(None)
    def step(S,l):
        T=set()
        for p,z,c,x,u,v in S:
            for d in range(3):
                if d==c: continue
                for L in ('012' if l in 'TU' else l):
                    y=worst(c,d) if L=='?' else ex(c,d,*[i for i in range(3) if i!=int(L)])
                    if max(y)<=0 and edge(c,x,y):
                        if l=='T':
                            if L not in u: T.add((p,z,d,y,tuple(sorted(u+(L,))),v))
                        elif l=='U':
                            if L not in v: T.add((p,z,d,y,u,tuple(sorted(v+(L,)))))
                        else: T.add((p,z,d,y,u,v))
        return frozenset(T)
    @lru_cache(None)
    def acc(S): return any(d==z and edge(z,x,ex(first,last,p,z)) for p,z,d,x,_,_ in S)
    def nxt(prev,nT,nU):
        for l in alph:
            if prev in 'TU?' and l in 'TU?': continue
            if l=='T' and nT==3 or l=='U' and (nU==3 or nT==0): continue
            yield l
    @lru_cache(None)
    def live(S,k,prev,nT,nU):
        if k==0: return nT>0 and not acc(S)
        return any(live(step(S,l),k-1,l,nT+(l=='T'),nU+(l=='U')) for l in nxt(prev,nT,nU))
    out={}
    for b in range(3,bmax+1):
        if (b+rho)%3!=tot: continue
        res=[]
        def go(S,w,nT,nU):
            if len(res)>400: return
            k=b-1-len(w); prev=w[-1] if w else '0'
            if not live(S,k,prev,nT,nU): return
            if k==0: res.append(w); return
            for l in nxt(prev,nT,nU): go(step(S,l),w+l,nT+(l=='T'),nU+(l=='U'))
        go(frozenset(st0),'',0,0); out[b]=res
    return out
if __name__=="__main__":
    for alph in ('012T','012TU','012TU?'):
        for rho in range(3):
            for b,w in run(rho,13,alph).items(): print(alph,rho,b,len(w),w[:24],flush=True)
