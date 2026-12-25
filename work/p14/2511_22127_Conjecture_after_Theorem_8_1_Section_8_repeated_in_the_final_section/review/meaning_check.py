"""Independent check: for every lattice on n<=5 labelled points (0 bottom, n-1 top, order
compatible with labels, distributivity NOT assumed), enumerate all operations satisfying SH2-SH4
and evaluate AT1 and the identity x*->y* = y*->x* exactly as in the Lean Statement."""
from itertools import combinations, product
def lattices(n):
    pr=[(i,j) for i in range(1,n-1) for j in range(i+1,n-1)]
    for r in range(len(pr)+1):
        for S in combinations(pr,r):
            le=[[i==j or i==0 or j==n-1 or (i,j) in S for j in range(n)] for i in range(n)]
            if any(le[i][j] and le[j][k] and not le[i][k] for i in range(n) for j in range(n) for k in range(n)): continue
            m=[[0]*n for _ in range(n)]; good=True
            for i in range(n):
                for j in range(n):
                    lb=[k for k in range(n) if le[k][i] and le[k][j]]
                    g=[k for k in lb if all(le[l][k] for l in lb)]
                    if not g: good=False
                    else: m[i][j]=g[0]
            if good: yield S,m      # finite, all meets and a top: a lattice
def ops(n,m):
    P=[(y,z) for y in range(n) for z in range(n)]
    c={p:[w for w in range(n) if m[p[0]][w]==m[p[0]][p[1]] and (p[0]!=p[1] or w==n-1)] for p in P}
    f={}
    def bad(p):
        for x in range(n):
            for q in P:
                r=(m[x][q[0]],m[x][q[1]])
                if (q==p or r==p) and q in f and r in f and m[x][f[q]]!=m[x][f[r]]: return True
        return False
    def rec(i):
        if i==len(P): yield dict(f); return
        for w in c[P[i]]:
            f[P[i]]=w
            if not bad(P[i]): yield from rec(i+1)
            del f[P[i]]
    yield from rec(0)
for n in range(1,6):
    L=sh=a=viol=noAT=conv=0
    for S,m in lattices(n):
        L+=1
        for f in ops(n,m):
            sh+=1; s=[f[x,0] for x in range(n)]
            at=all(s[f[s[x],x]]==n-1 for x in range(n))
            idt=all(f[s[x],s[y]]==f[s[y],s[x]] for x in range(n) for y in range(n))
            a+=at; viol+=at and not idt; noAT+=(not idt); conv+=idt and not at
    print(f"n={n}: labelled lattices {L}, semi-Heyting {sh}, AT1 {a}, AT1 but identity fails {viol}, identity fails {noAT}, identity without AT1 {conv}",flush=True)
