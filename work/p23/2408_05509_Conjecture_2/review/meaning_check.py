# Independent check of the literal hypothesis: for every permutation matrix P, some
# nonzero v has (P M) v = -v. Conventions: P as in the paper, P_ij = [s(j)=i].
# Checks conclusion sum = -k, and that every k has non-vacuous instances (also symmetric).
import itertools
for p,k in [(2,1),(3,1),(2,2),(3,2),(2,3),(3,3)]:
    vs=[v for v in itertools.product(range(p),repeat=k) if any(v)]
    perms=list(itertools.permutations(range(k))); n=sy=0
    for e in itertools.product(range(p),repeat=k*k):
        M=[e[i*k:(i+1)*k] for i in range(k)]
        mv=[(v,[sum(a*b for a,b in zip(r,v))%p for r in M]) for v in vs]
        # (P M v)_(s(j)) = (M v)_j
        if all(any(all((w[j]+v[s[j]])%p==0 for j in range(k)) for v,w in mv) for s in perms):
            n+=1; sy+=all(M[i][j]==M[j][i] for i in range(k) for j in range(k))
            assert (sum(e)+k)%p==0
    print(f"p={p} k={k}: {n} matrices satisfy the hypothesis ({sy} symmetric), all have sum -k")
