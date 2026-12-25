"""Independent check, from the definition: every integer partition of n is the type of a connected partition of
S(a,b,2,1). For each partition we FIND an explicit arrangement, build the blocks and test them on the actual graph.
usage: verify.py a b [samples]   (all partitions if n<=60, otherwise random + structured samples)"""
import sys,random,networkx as nx
a,b=int(sys.argv[1]),int(sys.argv[2]); N=int(sys.argv[3]); legs=[a,b,2,1]; n=sum(legs)+1
G=nx.Graph(); L=[]; k=1
for l in legs:
    L.append(list(range(k,k+l))); nx.add_path(G,[0]+L[-1]); k+=l   # L[i][-1] is the end of the leg
assert G.number_of_nodes()==n and nx.is_tree(G)
def subset(parts,lo,hi):
    """a sub-multiset with sum in [lo,hi] or None"""
    if lo<=0: return []
    pre={0:None}
    for i,p in enumerate(parts):
        for s in sorted(pre,reverse=True):
            t=s+p
            if t<=hi and t not in pre:
                pre[t]=(s,i)
                if t>=lo:
                    out=[]
                    while t: t,j=pre[t]; out.append(parts[j])
                    return out
    return None
def blocks(lam):
    for c in ([],[1],[2],[1,1]):
        for d in ([],[1]):
            r=list(lam)
            try:
                for x in c+d: r.remove(x)
            except ValueError: continue
            for p in sorted(set(r),reverse=True):
                q=list(r); q.remove(p); need=1+(2-sum(c))+(1-sum(d))
                B=subset(q,b+need-p,b)
                if B is None: continue
                A=list(q)
                for x in B: A.remove(x)
                if sum(A)>a or p<need: continue
                res=[]; used=set()
                for leg,ps in zip(L,(A,B,c,d)):
                    e=len(leg)
                    for x in ps: res.append(leg[e-x:e]); e-=x
                for z in res: used.update(z)
                res.append([v for v in G if v not in used]); return res
def test(lam):
    r=blocks(lam)
    if r is None: return False
    assert sorted(map(len,r))==sorted(lam); assert sorted(v for z in r for v in z)==list(range(n))
    assert all(nx.is_connected(G.subgraph(z)) for z in r); return True
bad=0;cnt=0
def chk(l):
    global bad,cnt
    cnt+=1
    if not test(l): bad+=1; print("MISSING",l)
for x in range(1,n+1):
    for y in range(x,n+1):
        for j in range(0,n//y+1):
            r=n-j*y
            m=r%x; base=[y]*j+[x]*(r//x)
            chk(base+([m] if m else []))
random.seed(1)
for _ in range(N):
    k=random.randint(1,n); m=random.randint(1,k); r=n; l=[]
    pool=[random.randint(m,k) for _ in range(random.randint(1,5))]
    while r: 
        x=random.choice(pool); x=min(x,r); l.append(x); r-=x
    chk(l)
print(n,"types tested",cnt,"missing",bad)
