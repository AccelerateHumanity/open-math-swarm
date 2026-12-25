"""Independent check (plain Python, no libraries) of the 11-vertex counterexample.
p0..p3 = 0..3, t = 4, s0..s5 = 5..10.  K_{4,6} minus s0p0,s1p1,s2p2, plus vertex t joined to s0,s1,s2,p3."""
from itertools import combinations
P=range(4); E={(i,5+j) for i in P for j in range(6)}-{(0,5),(1,6),(2,7)}|{(4,5),(4,6),(4,7),(3,4)}
def adj(n,E):
    a=[set() for _ in range(n)]
    for u,v in E: a[u].add(v); a[v].add(u)
    return a
def connected(a,X):
    X=set(X); 
    if not X: return True
    st=[next(iter(X))]; seen={st[0]}
    while st:
        for w in a[st.pop()]&X-seen: seen.add(w); st.append(w)
    return seen==X
def conn4(n,E):
    a=adj(n,E)
    return n>=5 and all(len(x)>=4 for x in a) and all(connected(a,set(range(n))-set(c)) for r in range(4) for c in combinations(range(n),r))
def ham(n,E):
    a=adj(n,E); full=(1<<n)-1; cur={(1,0)}
    for _ in range(n-1): cur={(m|1<<w,w) for m,v in cur for w in a[v] if not m>>w&1}
    return any(m==full and 0 in a[v] for m,v in cur)
def bip(n,E):
    a=adj(n,E); c={}
    for r in range(n):
        if r in c: continue
        c[r]=0; st=[r]
        while st:
            u=st.pop()
            for w in a[u]:
                if w not in c: c[w]=1-c[u]; st.append(w)
                elif c[w]==c[u]: return False
    return True
def contract(n,E,u,v): # u<v
    f=lambda x: u if x==v else (x-1 if x>v else x)
    return n-1,frozenset((min(f(a),f(b)),max(f(a),f(b))) for a,b in E if f(a)!=f(b))
G=(11,frozenset(E))
print("edges",len(E),"4-connected",conn4(*G),"hamiltonian",ham(*G),"bipartite",bip(*G))
# all proper minors that could be 4-connected: contract a set of edges, then delete edges keeping min degree 4.
# (a 4-connected minor with n' vertices of the connected graph G is a spanning subgraph of a contraction of G to n' vertices)
def subs(n,E,seen):  # all 4-connected spanning subgraphs of (n,E)
    if (n,E) in seen: return
    seen.add((n,E))
    if not conn4(n,E): return
    yield n,E
    for e in E: yield from subs(n,E-{e},seen)
print("proper 4-connected spanning subgraphs of G:",sum(1 for _ in subs(*G,set()))-1)
level={G}; seen=set(); bad=[]; tot=0
while level:
    level={contract(n,E,u,v) for n,E in level for u,v in E if n>5}
    c=0
    for Q in level:
        for H in subs(*Q,seen):
            c+=1
            if H[0]>=9 and not ham(*H): bad.append(H)
    if level: print("order",next(iter(level))[0],"quotients",len(level),"4-connected minors (labelled)",c,"non-hamiltonian so far",len(bad))
    if level and next(iter(level))[0]==9: break
print("G minor-minimal:",not bad,"(4-connected graphs on <=8 vertices are hamiltonian by Dirac)")
