"""Independent recheck of the data in solution.lean (own code; imports nothing from the author)."""
import re,sys
from fractions import Fraction as F
from itertools import combinations
src=open('/home/user/open-math-swarm/work/p16/2305_08331_Conjecture_1/solution.lean').read()
def arr(name):
    s=src[src.index('def '+name+' :'):]; s=s[s.index(':=')+2:]; d=0;o=''
    for ch in s:
        o+=ch
        d+=(ch=='[')-(ch==']')
        if ch==']' and d==0: break
    return eval(o.strip().lstrip('!').replace('some ','').replace('none','None'))
par,nxt,E,nbr,X,Y=[arr(k) for k in ('par','nxt','E','nbr','X','Y')]
n=32; assert len(par)==len(nxt)==len(nbr)==len(X)==len(Y)==n
Tset={frozenset((v,par[v])) for v in range(1,n)}
Cset={frozenset((v,nxt[v])) for v in range(n) if nxt[v] is not None}
Hs=Tset|Cset
assert len(Tset)==31 and len(Cset)==19 and not Tset&Cset and Hs=={frozenset(e) for e in E} and len(E)==50
adj={v:sorted(w for w in range(n) if frozenset((v,w)) in Hs) for v in range(n)}
assert [sorted(x) for x in nbr]==[adj[v] for v in range(n)]
assert all(par[v]<v for v in range(1,n))
deg=[sum(v in e for e in Tset) for v in range(n)]
leaves=[v for v in range(n) if deg[v]==1]; assert min(d for d in deg if d!=1)>=3
print('leaves',len(leaves),leaves,'internal degrees',{v:deg[v] for v in range(n) if deg[v]>1})
c=[5]
while nxt[c[-1]]!=5: c.append(nxt[c[-1]])
assert sorted(c)==leaves; print('outer cycle',c)
# parse bracket string, compare
s='((((....)(((..).)(.(..)))(...))((..).)).)..'
P=[0];st=[0]
for ch in s:
    if ch==')': st.pop(); continue
    P.append(st[-1])
    if ch=='(': st.append(len(P)-1)
assert P==par; print('bracket string gives the same parent list')
# cycles by minimal vertex, each found twice
def cyc(k):
    t=0
    def go(p):
        nonlocal t
        if len(p)==k: t+= p[0] in adj[p[-1]]; return
        for w in adj[p[-1]]:
            if w>p[0] and w not in p: go(p+[w])
    for v in range(n): go([v])
    return t//2
print('cycles',{k:cyc(k) for k in range(3,10)})
# second method for 6-cycles: opposite vertices joined by two disjoint 3-paths
bad=0
for a in range(n):
    by={}
    for u in adj[a]:
        for v in adj[u]:
            if v==a: continue
            for d in adj[v]:
                if d not in(a,u): by.setdefault(d,[]).append((u,v))
    for d,l in by.items():
        bad+=sum(not set(p)&set(q) for p,q in combinations(l,2))
print('pairs of disjoint 3-paths',bad)
# drawing: exact segment intersection, by solving the linear system rather than sign products
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
pt=list(zip(X,Y)); assert len(set(pt))==n
for a,b in E:
    for w in range(n):
        if w not in(a,b): assert cr((X[b]-X[a],Y[b]-Y[a]),(X[w]-X[a],Y[w]-Y[a]))
for (a,b),(c,d) in combinations(E,2):
    r=(X[b]-X[a],Y[b]-Y[a]); q=(X[d]-X[c],Y[d]-Y[c]); w=(X[c]-X[a],Y[c]-Y[a]); D=cr(r,q); sh={a,b}&{c,d}
    if D==0: assert not sh and cr(r,w)!=0; continue
    t=F(cr(w,q),D);u=F(cr(w,r),D)
    if 0<=t<=1 and 0<=u<=1:
        assert len(sh)==1; z=sh.pop(); assert (X[a]+t*r[0],Y[a]+t*r[1])==pt[z]
    else: assert not sh
print('straight-line drawing valid')
import networkx as nx
G=nx.Graph(E); assert nx.check_planarity(G)[0]; print('networkx planar; min degree',min(dict(G.degree).values()),'connectivity',nx.node_connectivity(G))
print('50 > 8/5*31 =',F(8*31,5))
