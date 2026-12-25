# independent check: naive Ol(G) for small G, compared with zsfg
import subprocess,itertools
from drive_groups import groups
def ol(g):
    els=list(itertools.product(*[range(m) for m in g])); z=tuple(0 for _ in g)
    add=lambda x,y:tuple((a+b)%m for a,b,m in zip(x,y,g)); best=0
    def rec(i,S,d):
        nonlocal best; best=max(best,d)
        for j in range(i,len(els)):
            T={add(s,els[j]) for s in S}
            if z in T: continue
            rec(j+1,S|T,d+1)
    rec(0,frozenset([z]),0); return best+1
for n in range(2,29):
    for g in groups(n):
        o=ol(g)
        r=[('FOUND' in subprocess.run(['./zsfg','100',str(k)]+[str(x) for x in g],capture_output=True,text=True).stdout) for k in (o-1,o)]
        print(n,g,o,'agree' if r==[True,False] else 'MISMATCH',flush=True)
