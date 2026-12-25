# independent check of hasK6 against brute force over all partitions-with-deletions (n=7,8)
import networkx as nx,subprocess,random,itertools
def brute(G):
    # contraction/deletion closure
    seen=set()
    def f(E,V):
        k=(E,V)
        if k in seen:return False
        seen.add(k)
        if len(V)<6 or len(E)<15:return False
        if len(V)==6:return len(E)==15
        for v in V:
            if f(frozenset(e for e in E if v not in e),V-{v}):return True
        for e in E:
            u,v=tuple(e)
            if f(frozenset(x for x in (frozenset(u if y==v else y for y in g) for g in E) if len(x)==2),V-{v}):return True
        return False
    return f(frozenset(frozenset(e) for e in G.edges()),frozenset(G.nodes()))
random.seed(1);gs=[]
for n,m in((7,250),(8,250),(9,120)):
    for _ in range(m):
        gs.append(nx.gnm_random_graph(n,random.randint(16,min(n*(n-1)//2,4*n-8)),seed=random.randrange(10**9)))
open('/root/lab/tmp/t.g6','w').write(''.join(nx.to_graph6_bytes(g,header=False).decode() for g in gs))
import sys
r=subprocess.run(['/root/lab/tmp/tk'],stdin=open('/root/lab/tmp/t.g6'),capture_output=True,text=True).stdout.split()
b=[str(int(brute(g))) for g in gs];print('agree',r==b,b.count('1'),len(b))
