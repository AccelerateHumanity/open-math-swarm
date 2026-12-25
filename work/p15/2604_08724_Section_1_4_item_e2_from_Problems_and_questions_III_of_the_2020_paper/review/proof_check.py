"""Independent brute force from the definitions: for F=Z/p, build H(F,l) and A,
form the compatibility graph on ALL of G (b~b' iff AB direct for B={b,b'}, tested by
disjointness of Ab and Ab'), list all maximal cliques = right subfactors, and do the
same on the left. Also check the 6n/no-wraparound lemma on Z/p for more (p,n)."""
import networkx as nx
from collections import Counter
def run(p,n,l):
    mul=lambda a,b:((a[0]+b[0])%p,(a[1]+b[1])%p,(a[2]+b[2]+l*a[0]*b[1])%p)
    G=[(x,y,z) for x in range(p) for y in range(p) for z in range(p)]
    C={k%p for k in range(-2*n,2*n+1) if (k and abs(k)<n) or abs(k)==2*n}
    A={(x,y,(x*x+y*y)%p) for x in range(p) for y in range(p)}|{(x,y,(x*x+y*y+x)%p) for x in range(p) if x not in C for y in range(p)}
    out=[]
    for side in 'RL':
        # who[g] = all b with g in Ab (or bA); two such b are incompatible
        who={g:[] for g in G}
        for b in G:
            for a in A: who[mul(a,b) if side=='R' else mul(b,a)].append(b)
        idx={g:i for i,g in enumerate(G)}
        bad=[0]*len(G)
        for g in G:
            m=0
            for b in who[g]: m|=1<<idx[b]
            for b in who[g]: bad[idx[b]]|=m
        full=(1<<len(G))-1
        H=nx.Graph(); H.add_nodes_from(range(len(G)))
        for i in range(len(G)):
            ok=full&~bad[i]&~(1<<i)
            while ok:
                j=(ok&-ok).bit_length()-1; ok&=ok-1; H.add_edge(i,j)
        for i,j in H.edges:
            u,v=G[i],G[j]; assert u[:2]==v[:2] and (u[2]-v[2])%p in C
        assert H.number_of_edges()==p**3*len(C)//2
        c=Counter(len(q) for q in nx.find_cliques(H))
        assert min(c)==2 and max(c)==n,(p,n,l,side,c)
        out.append((side,dict(c)))
    print(p,n,l,'|A|=',len(A),out,flush=True)
for p,n in((13,2),(17,2),(19,3)):
    for l in(0,1): run(p,n,l)
from sympy import primerange
t=0
for n in range(2,13):
    for p in primerange(6*n+1,6*n+80):
        C={k%p for k in range(-2*n,2*n+1) if (k and abs(k)<n) or abs(k)==2*n}
        assert 0 not in C and all(-c%p in C for c in C) and len(C)==2*n
        g=nx.Graph(); g.add_nodes_from(range(p)); g.add_edges_from((i,(i+c)%p) for i in range(p) for c in C)
        s={len(q) for q in nx.find_cliques(g)}
        assert min(s)==2 and max(s)==n; assert all((x-2*n)%p not in C for x in C); t+=1
print('clique lemma checked for',t,'pairs (p,n)')
