"""Exact enumeration of the 25 candidate double-normal directions of a tetrahedron,
the valid ones, and the orthogonal triples among valid ones; search over small integer tetrahedra."""
import itertools, random, sys
from fractions import Fraction as F
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def grads(V):
    u=[]
    for j in range(4):
        a,b,c=[V[k] for k in range(4) if k!=j]
        n=cross(sub(b,a),sub(c,a)); s=dot(n,sub(V[j],a))
        if s==0: return None
        u.append(tuple(F(x,s) for x in n))
    return u
def rank_dir(rows):
    for a,b in itertools.combinations(rows,2):
        c=cross(a,b)
        if any(c): return c if all(dot(r,c)==0 for r in rows) else None
    return 'degenerate'
def cands(V,u):
    out=[]
    for pat in itertools.product((1,0,-1),repeat=4):
        P=[j for j in range(4) if pat[j]==1]; M=[j for j in range(4) if pat[j]==-1]; Z=[j for j in range(4) if pat[j]==0]
        if not P or not M or P>M: continue
        rows=[sub(V[P[0]],V[j]) for j in P[1:]]+[sub(V[M[0]],V[j]) for j in M[1:]]+[u[j] for j in Z]
        e=rank_dir(rows)
        assert e not in (None,'degenerate')
        out.append((P,M,Z,e))
    return out
def valid(V,u,e):
    p=[dot(v,e) for v in V]; q=[dot(x,e) for x in u]
    return (max(p)-min(p))*sum(abs(x) for x in q)==2*dot(e,e)
def analyse(V):
    u=grads(V)
    if u is None: return None
    c=[x for x in cands(V,u) if valid(V,u,x[3])]
    pairs=[(i,j) for i,j in itertools.combinations(range(len(c)),2) if dot(c[i][3],c[j][3])==0]
    tr=[t for t in itertools.combinations(range(len(c)),3) if all((a,b) in pairs for a,b in itertools.combinations(t,2))]
    return c,pairs,tr
if __name__=="__main__":
    for V in ([(-4,0,0),(4,0,0),(1,2,1),(-1,-2,1)],[(-8,0,0),(8,0,0),(4,2,1),(-4,-2,1)]):
        c,p,t=analyse(V); print(V,len(c),[(x[0],x[1],tuple(map(str,x[3]))) for x in c],p,t)
    random.seed(1); best=None; tot=bad=0
    for _ in range(40000):
        V=[(0,0,0)]+[tuple(random.randint(-4,4) for _ in range(3)) for _ in range(3)]
        r=analyse(V)
        if r is None: continue
        tot+=1
        c,p,t=r
        if t: continue
        bad+=1
        k=(len(p),len(c),sum(abs(x) for v in V for x in v))
        if best is None or k<best: best=k; print(k,V,[(x[0],x[1],tuple(map(str,x[3]))) for x in c],p,flush=True)
    print("no orthogonal triple:",bad,"of",tot)
