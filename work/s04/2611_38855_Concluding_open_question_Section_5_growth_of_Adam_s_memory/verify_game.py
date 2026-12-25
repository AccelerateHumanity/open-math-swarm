# Independent checker: given a poset (list of strict relations) on elements a1,b1,...,ak,bk and a set Pre,
# build the arena described in writeup.md and check
#  (1) Adam wins (attractor computation on the product with visited color sets),
#  (2) the lower-bound certificate: for each color i an Eve-only path s -> ... -> c visiting all colors but i,
#      and for each option j != i a continuation of option j visiting color i.
import sys, json, itertools
def build(k, rel, pre):
    els=[f"{x}{i}" for i in range(1,k+1) for x in "ab"]
    col={u:int(u[1:])-1 for u in els}
    lt=set(map(tuple,rel))
    # transitive closure check
    for (u,v) in list(lt):
        assert (v,u) not in lt and u!=v
    for u,v,w in itertools.product(els,repeat=3):
        if (u,v) in lt and (v,w) in lt: assert (u,w) in lt, (u,v,w)
    for (u,v) in lt:
        if u in pre: assert v in pre
    V=['s','c']+els+[f"o{j}" for j in range(1,k+1)]
    E={v:set() for v in V}
    for u in pre: E['s'].add(u)
    for (u,v) in lt: E[u].add(v)
    for u in els: E[u].add('c')
    U={}
    for j in range(k):
        U[j]={u for u in els if col[u]!=j and all(not((u,w) in lt) for w in els if col[w]==j)}
        E['c'].add(f"o{j+1}")
        for u in U[j]: E[f"o{j+1}"].add(u)
    for v in V: assert E[v], v
    return V,E,col,U,lt
def adam_wins(k,V,E,col,adam={'c'}):
    full=(1<<k)-1
    cm=lambda v:(1<<col[v]) if v in col else 0
    win=set((v,full) for v in V)  # Eve-winning states (vertex, visited)
    states=[(v,S) for v in V for S in range(1<<k)]
    changed=True
    while changed:
        changed=False
        for (v,S) in states:
            if (v,S) in win: continue
            succ=[(w,S|cm(w)) for w in E[v]]
            if (v in adam and all(x in win for x in succ)) or (v not in adam and any(x in win for x in succ)):
                win.add((v,S)); changed=True
    return ('s',cm('s')) not in win
def certificate(k,V,E,col,U,lt,pre):
    els=list(col)
    cert={}
    for i in range(k):
        # find chain in pre covering all colors but i, avoiding color i
        cand=[u for u in els if u in pre and col[u]!=i]
        found=None
        for choice in itertools.product(*[[u for u in cand if col[u]==l] for l in range(k) if l!=i]):
            if all((u,v) in lt or (v,u) in lt for u,v in itertools.combinations(choice,2)):
                found=sorted(choice,key=lambda u:sum((w,u) in lt for w in choice)); break
        if not found: return None
        thr={}
        for j in range(k):
            if j==i: continue
            t=[u for u in U[j] if col[u]==i]
            if not t: return None
            thr[j+1]=t[0]
        cert[i+1]={'path':['s']+found+['c'],'threats':thr}
    # check paths are paths in the arena
    for i,cv in cert.items():
        p=cv['path']
        for x,y in zip(p,p[1:]): assert y in E[x]
    return cert
if __name__=="__main__":
    d=json.load(open(sys.argv[1]))
    k=d['k']; pre=set(d.get('pre',[f"{x}{i}" for i in range(1,k+1) for x in "ab"]))
    V,E,col,U,lt=build(k,d['rel'],pre)
    print("vertices",len(V),"edges",sum(len(E[v]) for v in V))
    print("Adam wins:",adam_wins(k,V,E,col))
    c=certificate(k,V,E,col,U,lt,pre)
    print("certificate:",json.dumps(c) if c else None)
