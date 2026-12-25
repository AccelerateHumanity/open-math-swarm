"""Independent brute-force check from the definition: S={s1..s5} with a chain on positions 2,3,4
and lambda=(3,3,2,1,1); second example a=1,1,3,4,4 with multiplicities 1,3,1."""
from itertools import permutations
def poset(lam,rel):
    m=len(lam)
    P=sorted(set(p for p in permutations(lam) if all(p[i-1]>=p[j-1] for i,j in rel)),reverse=True)
    le=lambda a,b:all(x>=y for k in range(1,m+1) for x,y in zip(sorted(a[:k],reverse=True),sorted(b[:k],reverse=True)))
    return P,le
def pure_shell(F,done=None):
    """all shellings (non-pure): backtracking over facet orders, exact, memoised on the set used"""
    n=len(F);F=[frozenset(f) for f in F];dead=set()
    def ok(j,used):
        I=[F[j]&F[i] for i in used]
        mx=[s for s in I if not any(s<t for t in I)]
        return all(len(s)==len(F[j])-1 for s in mx)
    def go(used):
        if len(used)==n:return []
        if used in dead:return None
        for j in range(n):
            if j not in used and (not used or ok(j,used)):
                r=go(used|{j})
                if r is not None:return [j]+r
        dead.add(used);return None
    return go(frozenset())
for lam,rel in [((3,2,2,1),[(1,2)]),((3,3,2,1,1),[(2,3),(3,4),(2,4)]),((3,2,2,2,1),[(1,2),(4,5)])]:
    P,le=poset(lam,rel);n=len(P)
    lt={(a,b) for a in P for b in P if a!=b and le(a,b)}
    cov=[(a,b) for a,b in lt if not any((a,c) in lt and (c,b) in lt for c in P)]
    print("lambda",lam,"rel",rel,"size",n)
    for a in P: print("  ",*a,"-> ",[''.join(map(str,b)) for x,b in cov if x==a])
    ch=[];up={a:[b for x,b in cov if x==a] for a in P}
    def rec(c):
        if not up[c[-1]]:ch.append(c);return
        for b in up[c[-1]]:rec(c+[b])
    for a in P:
        if not any(b==a for _,b in cov):rec([a])
    for c in ch:print("   chain",' '.join(''.join(map(str,x)) for x in c))
    r=pure_shell(ch);print("   shelling:",r)
