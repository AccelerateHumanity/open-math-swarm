# classify survivors of support_search: factor over Q, find Galois groups of the factors (PARI)
import sys, collections
import cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9)
x=pari('x'); cache={}; cnt=collections.Counter(); hits=[]
def info(f):
    k=str(f)
    if k not in cache:
        d=int(pari.poldegree(f))
        # normal polynomials (regular Galois action) are recognised by galoisinit; order 8: [8,1]=C8, [8,4]=Q8
        g=pari.galoisinit(f) if d in (4,8,16) else 0
        cache[k]=(str(pari.galoisidentify(g)),) if g!=0 else ('-',)
    return cache[k]
seen=set()
for fn in sys.argv[1:]:
    for line in open(fn):
        a,w=line.split('|',1); c=list(map(int,a.split()))[1:]
        t=tuple(c)
        if t in seen: continue
        seen.add(t)
        P=pari.Pol(c[::-1]); F=pari.factor(P)
        fs=[F[0][i] for i in range(len(F[0]))]
        gs=[]
        for f in fs:
            d=int(pari.poldegree(f))
            if d>=3: gs.append((d,)+info(f))
            elif d==2: gs.append((2,str(pari.quaddisc(pari.poldisc(f)))))
            else: gs.append((1,str(-f(0) if 0 else f)))
        cnt[tuple(sorted(g[0] for g in gs))]+=1
        for g in gs:
            if g[0]>=8 and g[1]!='-':
                cnt[('NORMAL',)+g]+=1; hits.append((fs,gs,w.strip()))
for k,v in cnt.most_common(): print(v,k)
print("HITS",len(hits))
for h in hits: print(h)
