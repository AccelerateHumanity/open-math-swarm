# abelian-group-invariant linear 4-uniform hypergraphs of degree 6 or 7, crown-free? (Z_n and Z_a x Z_b)
import itertools,sys,time
T=time.time()
def run(a,b):
    n=a*b;add=[[((x//b+y//b)%a)*b+(x%b+y%b)%b for y in range(n)] for x in range(n)]
    neg=[next(y for y in range(n) if add[x][y]==0) for x in range(n)]
    full=[];short=[];seen=set()
    for t in itertools.combinations(range(1,n),3):
        B=(0,)+t
        o=frozenset(frozenset(add[g][x] for x in B) for g in range(n))
        k=min(tuple(sorted(s)) for s in o)
        if k in seen: continue
        seen.add(k);deg=4*len(o)//n
        cnt=sum(1 for e in o for x in e if x==0)
        D=set();ok=True
        l=[e for e in o if 0 in e]
        s=[x for e in l for x in e if x]
        if len(s)!=len(set(s)): continue
        (full if len(l)==4 else short).append((frozenset(s),l,o))
    def crown(E):
        adj={v:[e for e in E if v in e] for v in range(n)}
        for e in E:
            if 0 not in e: continue
            L=[[f for f in adj[v] if f!=e] for v in e]
            for i,j,k in itertools.combinations(range(4),3):
                for f in L[i]:
                    for g in L[j]:
                        if f&g: continue
                        for h in L[k]:
                            if not f&h and not g&h: return True
        return False
    tested=0
    sh=[(s,o,len(l)) for s,l,o in short]
    combos=[(s,o,d) for s,o,d in sh]
    for (s,o,d),(s2,o2,d2) in itertools.combinations(sh,2):
        if not s&s2: combos.append((s|s2,o|o2,d+d2))
    for s,l,o in full:
        for s2,o2,d2 in combos:
            if d2>=2 and 4+d2<8 and not s&s2:
                tested+=1
                if not crown(o|o2): print('FOUND',a,b,4+d2,[sorted(x) for x in o|o2 if 0 in x],flush=True);return
    print(a,b,'tested',tested,round(time.time()-T),flush=True)
for n in range(18,44,2):
    for a in range(1,n+1):
        if n%a==0 and (n//a)%a==0: run(a,n//a)
    if time.time()-T>240:break
