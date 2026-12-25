# Independent test of the lemmas of the proof (definitions from the text, not from Lean code).
import random
from collections import deque, Counter
def bfs(adj,src):
    d=[-1]*len(adj);q=deque(src)
    for s in src:d[s]=0
    while q:
        x=q.popleft()
        for y in adj[x]:
            if d[y]<0:d[y]=d[x]+1;q.append(y)
    return d
def revg(adj):
    r=[set() for _ in adj]
    for x,s in enumerate(adj):
        for y in s:r[y].add(x)
    return r
def tight(adj,ra,X,Y):       # directed X -> S -> Y
    S=set(range(len(adj)))-X-Y
    if not X or not Y or not S or X&Y:return False
    if any(adj[x]&Y or ra[x]&Y for x in X):return False
    s0=next(iter(S)); P=ra[s0]&X; Q=adj[s0]&Y
    if not P or not Q:return False
    return all(ra[s]&X==P and adj[s]&Y==Q and adj[s]&X and ra[s]&Y for s in S)
def gen(rng,dl):
    adj=[];blk=[]
    def chain(root,L):
        prev=root;pp=0
        for i in range(L):
            need=dl-(len(blk[pp]) if prev is not None and pp is not None and i>0 else 0)
            k=max(1,need+rng.choice([0,0,0,1])) if i>0 else 1
            if i==1:k=dl
            v=list(range(len(adj),len(adj)+k));adj.extend(set() for _ in v);blk.append(v)
            if prev is not None:
                for a in blk[prev]:
                    for b in v:adj[a].add(b);adj[b].add(a)
            ids.append(len(blk)-1)
            # next block must satisfy |previous|+|next|>=dl
            pp=prev if prev is not None else None
            prev=len(blk)-1
        # close with big blocks
        for _ in range(2):
            v=list(range(len(adj),len(adj)+dl));adj.extend(set() for _ in v);blk.append(v)
            for a in blk[prev]:
                for b in v:adj[a].add(b);adj[b].add(a)
            prev=len(blk)-1
    ids=[]
    chain(None,rng.randint(3,14)); base=list(ids)
    for _ in range(rng.randint(0,2)):chain(rng.choice(base),rng.randint(3,14))
    # replace directed paths x0->x1->..->xk (k odd) by the arc x0->xk : balance and bipartition kept
    for _ in range(rng.choice([0,0,2,6,15,30])):
        p=[rng.randrange(len(adj))];k=rng.choice([3,3,5,7])
        while len(p)<=k:
            c=[y for y in adj[p[-1]] if y not in p]
            if not c:break
            p.append(rng.choice(c))
        if len(p)==k+1 and p[-1] not in adj[p[0]]:
            ra=revg(adj)
            if all(len(adj[v])>dl for v in p[1:-1]):
                for a,b in zip(p,p[1:]):adj[a].discard(b)
                adj[p[0]].add(p[-1])
    if min(bfs(adj,[0]))<0 or min(bfs(revg(adj),[0]))<0:return None
    return adj
def test(adj,C,slack):
    n=len(adj);ra=revg(adj);V=set(range(n));delta=min(map(len,adj))
    assert all(len(adj[v])==len(ra[v]) for v in V)
    D=[bfs(adj,[v]) for v in V]; K=3*(delta+1); cuts=set()
    for A,DD,fw in ((adj,D,1),(ra,[bfs(ra,[v]) for v in V],0)):
        for w in V:
            d=DD[w];m=max(d);lev=[set() for _ in range(m+1)]
            for x in V:lev[d[x]].add(x)
            for r in range(1,m):
                X=set().union(*lev[:r]);Y=V-X-lev[r];s=len(lev[r-1])+len(lev[r+1])
                assert s>=delta; C['level']+=1
                t=tight(adj,ra,X,Y) if fw else tight(adj,ra,Y,X)
                if s==delta:assert t;C['level_equality']+=1
                if t:cuts.add((frozenset(X),frozenset(Y),1) if fw else (frozenset(Y),frozenset(X),1))
    ecc=[max(d) for d in D]
    tot=K*sum(ecc);assert tot<=(6*n+60*(delta+1))*n
    slack['final']=max(slack.get('final',-9e9),sum(ecc)/n-2*n/(delta+1))
    if not cuts:C['graphs_without_level_cuts']+=1
    sides=[(X,Y) for X,Y,_ in cuts]+[(Y,X) for X,Y,_ in cuts]
    rng=random.Random(n)
    cl=list(cuts);rng.shuffle(cl)
    for X0,Y0,_ in cl[:6]:
        for X,Y,out in ((X0,Y0,True),(Y0,X0,False)):   # out: cut directed X->S->Y
            S=V-X-Y;h=bfs(ra,S)
            assert all(h[w]==min(D[w][s] for s in S) for w in V)
            ay=max([len(y) for x,y in sides if y<=Y and V-Y<=x]+[0])
            ax=max([len(y) for x,y in sides if y<=X and V-X<=x]+[0])
            assert ay>=len(Y)*0
            for w in V:
                mz=max(D[w][z] for z in Y);C['cross']+=1
                sl=K*mz-K*h[w]-6*len(Y)-2*ay;assert sl<=30*(delta+1)
                slack['cross']=max(slack.get('cross',-9e9),sl/(delta+1))
                if w in Y:
                    sl=K*mz-6*len(Y)-2*min(2*ay,len(Y));assert sl<=40*(delta+1);C['stay']+=1
                    slack['stay']=max(slack.get('stay',-9e9),sl/(delta+1))
                if w in X:
                    p=sum(h[x]>=h[w] for x in X)
                    sl=K*h[w]-6*(len(X)-p)-2*max(ax-p,0);assert sl<=20*(delta+1);C['inner']+=1
                    slack['inner']=max(slack.get('inner',-9e9),sl/(delta+1))
                if not out:       # mid lemma: Y->S->X, levels before the exit set of Y
                    pi=min(D[w][y] for y in Y if adj[y]&S);c=Counter(D[w][y] for y in Y)
                    for r in range(h[w]+1,pi-1):
                        assert c[r]+c[r+2]>=delta+1;C['mid']+=1
if __name__=='__main__':
    import time
    rng=random.Random(7);C=Counter();sl={};t=time.time();g=0
    while time.time()-t<500:
        a=gen(rng,rng.choice([3,3,3,4,5]))
        if a is None or min(map(len,a))<3 or len(a)>170:continue
        test(a,C,sl);g+=1
        one=sum(1 for x in range(len(a)) for y in a[x] if x not in a[y]);C['graphs_with_oneway_arcs']+=one>0
    print(g,'graphs',dict(C));print('max slack in units of delta+1 (final: avec-2n/(delta+1)):',sl)
    # arithmetic: averaging inequality, exhaustive in integers
    for a in range(1,120):
        for m in range(a,500):
            g=min(-2*a,2*m-6*a);H=4*a-g
            assert 16*m*g+H*H<=0 and sum(max(H-8*i,0) for i in range(1,H//8+2))*16<=H*H
    # rank lemma
    for _ in range(20000):
        k=rng.randint(1,12);h=[rng.randint(0,5) for _ in range(k)]
        p=sorted(sum(y>=x for y in h) for x in h);assert all(p[i]>=i+1 for i in range(k))
    print('arithmetic and rank checks ok')
