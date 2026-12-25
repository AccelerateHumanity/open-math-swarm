# exact facet inequalities a.x <= b of the 6-dim polytopes of Clarke Examples 5.6, 5.7 (coordinates without h)
import itertools, sympy as sp, sys
EX={'5.6':([(1,0,0,0,0,0),(0,0,1,0,0,0),(0,1,0,1,1,0),(0,0,1,1,1,0),(0,0,0,1,0,0),(0,0,0,0,0,1),(1,1,0,0,1,0),(1,1,0,0,0,1)],[3,4,5,0,1,2]),
    '5.7':([(-1,0,0,1,-1,0),(-1,0,1,0,0,-1),(0,0,0,1,1,1),(0,0,1,0,1,1),(1,-1,1,1,-1,-1),(1,-1,1,1,0,0),(1,1,0,1,1,1),(1,1,1,0,1,1)],[0,1,3,2,5,4])}
def facets(V):
    F=set()
    for S in itertools.combinations(V,6):
        M=sp.Matrix([list(v)+[1] for v in S]); ns=M.nullspace()
        if len(ns)!=1: continue
        w=ns[0]; l=sp.ilcm(*[x.q for x in w]); w=[int(x*l) for x in w]; g=sp.igcd(*w); w=[x//g for x in w]
        a=w[:6]; c=-w[6]; vals=[sum(x*y for x,y in zip(a,v)) for v in V]
        if all(x<=c for x in vals): F.add((tuple(a),c))
        elif all(x>=c for x in vals): F.add((tuple(-x for x in a),-c))
    return sorted(F)
if __name__=='__main__':
    nm=sys.argv[1]; V,perm=EX[nm]; F=facets(V)
    print(len(F)); [print(*a,b) for a,b in F]
    lo=[min(v[i] for v in V) for i in range(6)]; hi=[max(v[i] for v in V) for i in range(6)]
    print(*lo); print(*hi); print(*perm)
