# Lean tables against the written description; link of every edge of the 12-pentachora example.
import re, os
from itertools import combinations
from proof_recheck import build, analyse, order_map
t=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
def tab(n):
    b=t[t.index('def '+n):]; b=b[b.index(':=')+2:]; b=b[:b.index(']]')+2]; return eval(b.replace('!','').strip())
N,F,L=tab('exNbr'),tab('exFacet'),tab('exLabel')
G=build(3); idx=lambda s: s[1] if s[0]=='C' else 3+3*s[1]+s[2]
print("tables agree with description:",all((N[idx(s)][i],F[idx(s)][i])==(idx(u),j) for (s,i),(u,j,_) in G.items()))
for s in range(12):
    for i in range(5):
        a,b=N[s][i],F[s][i]; assert (N[a][b],F[a][b])==(s,i)!=(a,b)
        for x,y in order_map(i,b).items(): assert L[s][x]==L[a][y]
print("labels used:",len({l for r in L for l in r}))
fv,ok,cl=analyse(G)
for comp in cl[2]:
    # link: one triangle per (pentachoron, edge); vertices x and edges {x,y} in the complement; union-find along gluings
    tri=[(s,e) for s,e in comp]; par={}
    def find(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    for s,e in tri:
        c=[x for x in range(5) if x not in e]
        for i in c:
            u,j,p=G[s,i]; e2=tuple(sorted(p[x] for x in e)); r=[x for x in c if x!=i]
            for x in r: par[find((s,e,x))]=find((u,e2,p[x]))
    V=len({find((s,e,x)) for s,e in tri for x in range(5) if x not in e}); T=len(tri)
    chi=V-3*T//2+T
    # orientability: 2-colour triangles, sign from induced permutation of e followed by complement
    if chi!=2:
        col={tri[0]:1}; st=[tri[0]]; ori=True
        def sgn(a): return (-1)**sum(a[i]>a[j] for i in range(len(a)) for j in range(i+1,len(a)))
        while st:
            s,e=st.pop(); c=[x for x in range(5) if x not in e]
            for i in c:
                u,j,p=G[s,i]; e2=tuple(sorted(p[x] for x in e)); q=dict(p); q[i]=j
                w=-col[s,e]*sgn([q[x] for x in c])
                if (u,e2) in col: ori&=col[u,e2]==w
                else: col[u,e2]=w; st.append((u,e2))
        print("singular edge: triangles",T,"vertices",V,"chi",chi,"orientable",ori)
