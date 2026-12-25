"""Independent check of the example: tables are parsed from solution.lean, not from example.py.
Checks closedness, involution, connectedness, f-vector, non-trivial self-identification of faces, edge links (surfaces, chi)."""
import re,sys
from itertools import combinations,permutations
from collections import defaultdict
src=open(__file__.rsplit('/',2)[0]+'/solution.lean').read()
def table(name):
    body=src.split('def '+name+' ')[1].split(':=')[1].split('\n\n')[0]
    rows=[list(map(int,r.split(','))) for r in re.findall(r'!\[([\d, ]+)\]',body)]
    assert len(rows)==12 and all(len(r)==5 for r in rows); return rows
N,F=table('exNbr'),table('exFacet')
def op(i,j):
    a=[x for x in range(5) if x!=i]; b=[x for x in range(5) if x!=j]; d=dict(zip(a,b)); d[i]=j; return d
for s in range(12):
    for i in range(5):
        t,j=N[s][i],F[s][i]; assert (t,j)!=(s,i) and N[t][j]==s and F[t][j]==i
        p,q=op(i,j),op(j,i); assert all(q[p[x]]==x for x in range(5))
def classes(items,moves):
    adj=defaultdict(set)
    for a,b in moves: adj[a].add(b); adj[b].add(a)
    c={}
    for x in items:
        if x in c: continue
        c[x]=x; st=[x]
        while st:
            for z in adj[st.pop()]:
                if z not in c: c[z]=x; st.append(z)
    return c
G=[(s,i,N[s][i],op(i,F[s][i])) for s in range(12) for i in range(5)]
print("connected:",len(set(classes(range(12),[(s,t) for s,i,t,p in G]).values()))==1)
f=[];bad=[]
for k in range(1,6):
    un=[(s,c) for s in range(12) for c in combinations(range(5),k)]
    mv=[((s,c),(t,tuple(sorted(p[x] for x in c)))) for s,i,t,p in G for c in combinations(range(5),k) if i not in c]
    f.append(len(set(classes(un,mv).values())))
    od=[(s,c) for s in range(12) for c in permutations(range(5),k)]
    mo=[((s,c),(t,tuple(p[x] for x in c))) for s,i,t,p in G for c in permutations(range(5),k) if i not in c]
    C=classes(od,mo)
    bad.append(sum(C[(s,c)]==C[(s,d)] for s,u in un for c in [u] for d in permutations(u) if d!=c))
print("f-vector",f,"non-trivial self-identifications by dimension",bad,"f0-f4/2-4 =",f[0]-f[4]/2-4)
try:
    import regina
    T=regina.Triangulation4(); P=[T.newPentachoron() for _ in range(12)]
    for s,i,t,p in G:
        if P[s].adjacentSimplex(i) is None: P[s].join(i,P[t],regina.Perm5(*[p[x] for x in range(5)]))
    print("Regina",regina.versionString(),"fVector",T.fVector(),"closed",not T.hasBoundaryFacets(),"connected",T.isConnected(),"orientable",T.isOrientable())
    print("Regina bad self-identification: edges",sum(e.hasBadIdentification() for e in T.edges()),"triangles",sum(e.hasBadIdentification() for e in T.triangles()))
    print("Regina edges with non-sphere link:",[(e.index(),e.degree(),e.buildLink().eulerChar(),e.buildLink().isConnected(),e.buildLink().isOrientable()) for e in T.edges() if e.buildLink().eulerChar()!=2])
except ImportError: print("regina not installed")
