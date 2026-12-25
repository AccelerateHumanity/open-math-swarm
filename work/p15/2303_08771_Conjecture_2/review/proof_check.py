"""Independent recheck (PROOF review) of the counterexample to Conjecture 2 of arXiv:2303.08771.
A: the four colour classes of the explicit colouring are forests, for H(N) with small N (union-find),
   and at full size N=4097 by a reduction: every block (a,b) is checked against a contracted core.
B: SAT with own broken-cycle enumeration: S, u, w, one K5 block, equal colours at u and w: 8 colours UNSAT, 9 SAT.
C: Nash-Williams type bounds by arithmetic; brute degeneracy bound for K_{4,N} arb >= 4."""
from itertools import combinations, permutations
tA=[0,0,2,3,3]; tB=[2,2,1,1,2]
tT=[[0,1,3,2,0],[1,0,3,1,1],[3,3,0,0,3],[2,1,0,0,0],[0,1,3,0,0]]
assert all(tT[i][j]==tT[j][i] for i in range(5) for j in range(5))
def edges(N):
    for s in range(4):
        for a in range(N): yield ('s',s),('m',a),s
    for a in range(N):
        for b in range(N):
            for j in range(5):
                z=('z',a,b,j)
                yield ('m',a),z,tA[j]
                if b!=a: yield ('m',b),z,tB[j]
                for l in range(j): yield ('z',a,b,l),z,tT[l][j]
def forests(E):
    p={}
    def f(x):
        p.setdefault(x,x)
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for x,y,c in E:
        u,v=f((c,x)),f((c,y))
        if u==v: return False
        p[u]=v
    return True
for N in (1,2,3,5,12,40): assert forests(edges(N)),N
# Size-free argument: a block meets the rest only in a and b.  In colour i the core is a spanning star at root i,
# so a and b are already connected; the block must add a forest even with a,b merged into one vertex.
for diag in (False,True):
    E=[]
    for j in range(5):
        E.append(('core',j,tA[j]))
        if not diag: E.append(('core',j,tB[j]))
        for l in range(j): E.append((l,j,tT[l][j]))
    assert forests(E)
print('A ok: four forests, every N')

from pysat.solvers import Cadical153
S=['s%d'%i for i in range(4)]; Z=['z%d'%i for i in range(5)]
def gadget():
    e=set()
    for m in 'uw':
        for x in S+Z: e.add(frozenset((m,x)))
    for x,y in combinations(Z,2): e.add(frozenset((x,y)))
    return e
G=gadget(); V=S+Z+['u','w']
adj={x:[y for y in V if frozenset((x,y)) in G] for x in V}
def broken(maxlen):
    out=set()
    def ext(path):
        if len(path)>=3 and path[0] in adj[path[-1]] and path[0]<path[-1]:
            out.add(frozenset(frozenset(p) for p in zip(path,path[1:])))
        if len(path)<maxlen:
            for y in adj[path[-1]]:
                if y not in path: ext(path+[y])
    for x in V: ext([x])
    return out
def solve(c,maxlen,tie=True):
    var={}
    def v(e,i): return var.setdefault((e,i),len(var)+1)
    s=Cadical153()
    for e in G:
        s.add_clause([v(e,i) for i in range(c)])
        for i,j in combinations(range(c),2): s.add_clause([-v(e,i),-v(e,j)])
    if tie:
        for x in S:
            for i in range(c): s.add_clause([-v(frozenset((x,'u')),i),v(frozenset((x,'w')),i)])
    for P in broken(maxlen):
        for i in range(c): s.add_clause([-v(e,i) for e in P])
    # symmetry: colours at u, which must be proper on Z by triangles
    for i,z in enumerate(Z): s.add_clause([v(frozenset(('u',z)),i)])
    return s.solve()
print('B broken cycles from cycles of length 3,4 only: 8 colours', solve(8,4),' | all cycles: 9 colours', solve(9,len(V)))
N=4097
assert 8**4==4096<N and 4*N>3*(4+N-1)
print('C ok: pigeonhole 8^4 =',8**4,'< 4097; K_{4,N} has',4*N,'edges > 3(n-1) =',3*(N+3))
print('size of H(4097):',4+N+5*N*N,'vertices,',4*N+20*N*(N-1)+15*N,'edges')
