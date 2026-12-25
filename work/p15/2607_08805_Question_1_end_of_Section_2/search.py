import random,json,sys
E=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]; E0=[(0,0)]+E
add=lambda a,b:(a[0]+b[0],a[1]+b[1]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1])
det=lambda v,w:v[0]*w[1]-v[1]*w[0]
norm=lambda v:v[0]**2+v[0]*v[1]+v[1]**2   # x*1+y*t ; units 1,t,t-1
def pos(v): return v if v>(0,0) else (-v[0],-v[1])
def isz(v,w): # w in Z v
    if v is None: return w==(0,0)
    if det(v,w): return False
    k=(w[0]//v[0]) if v[0] else w[1]//v[1]
    return (k*v[0],k*v[1])==w
def bads(S,P,Q):
    b=set()
    for X in (S+P,S+Q):
        for i in range(len(X)):
            for j in range(i):
                for e in E0: b.add(pos(sub(sub(X[i],X[j]),e)))
    return b
def ok(v,S,P,Q):
    for q in Q:
        for e in E0:
            z=add(q,e)
            if not any(isz(v,sub(sub(z,x),f)) for x in S+P for f in E0): return False
    return all(not isz(v,w) for w in bads(S,P,Q))
def cost(v,S,P,Q,known):
    m=0
    for w in bads(S,P,Q):
        if w in known: continue
        d=abs(det(v,w)) if v else norm(w)
        if v and d==0: return None
        m=max(m,d)
    return m
def gadgets(v,tries,rng):
    """random P3 gadgets, b=0"""
    adj=lambda x,y:any(isz(v,sub(sub(x,y),e)) for e in E)
    for _ in range(tries):
        a,c=rng.sample(E,2)
        if isz(v,sub(a,c)) or adj(a,c): continue
        need=[add(q,e) for q in(a,c) for e in E]; need=[u for u in need if not isz(v,u)]
        S=[];fail=False; rng.shuffle(need)
        for u in need:
            if any(isz(v,sub(sub(u,x),f)) for x in S for f in E0): continue
            if any(isz(v,sub(u,x)) for x in(a,c)): continue
            o=[]
            for f in E0:
                x=add(u,f)
                if any(isz(v,sub(sub(x,y),g)) for y in S+[(0,0),a,c] for g in E0): continue
                o.append(x)
            if not o: fail=True;break
            S.append(rng.choice(o))
        if not fail: yield S,[(0,0)],[a,c]
if __name__=="__main__":
    rng=random.Random(1)
    best=None
    for g in gadgets(None,20000,rng):
        assert ok(None,*g)
        k=(len(bads(*g)),cost(None,*g,set()))
        if best is None or k<best[0]: best=(k,g)
    print(best)
    g0=best[1]; B=sorted(bads(*g0),key=norm); known={(1,0),(0,1),(1,-1)}
    # linear gadgets in coordinate direction r (relation makes the graph C_n(1..k)[..])
    cert=[]
    lin=[([0,12],[4,8],[3,6,9]),([0,12],[6],[4,8]),([0,6],[3],[2,4])]
    # include special small vectors even if not in B
    box=[(x,y) for x in range(-3,4) for y in range(-3,4) if (x,y)>(0,0) and norm((x,y))in(3,4,7,9)]
    B=sorted(set(B)|{v for v in box if norm(v)!=9 or v in((0,3),(3,0),(3,-3))},key=lambda v:(norm(v),v))
    for v in B:
        if v in known: continue
        bb=None
        cand=[]
        for r in E:
            for A in lin: cand.append(tuple([(k*r[0],k*r[1]) for k in L] for L in A))
        # circumference-3 cylinder: layers k*r, positions j*r2, relation 3*r2=0
        for r in E:
            for r2 in E:
                if sub(r,r2) in E:
                    f=lambda L:[(k*r[0]+j*r2[0],k*r[1]+j*r2[1]) for k,j in L]
                    cand.append((f([(0,0),(4,1)]),f([(2,0)]),f([(1,1),(2,2),(3,0)])))
        for g in cand+list(gadgets(v,4000,rng)):
            if not ok(v,*g): continue
            c=cost(v,*g,known)
            if c is None: continue
            k=(c,len(g[0]))
            if bb is None or k<bb[0]: bb=(k,g)
        print(v,norm(v),bb,flush=True)
        if bb: known.add(v); cert.append((v,bb[1]))
    json.dump(dict(g0=g0,cert=cert),open('cert.json','w'))
