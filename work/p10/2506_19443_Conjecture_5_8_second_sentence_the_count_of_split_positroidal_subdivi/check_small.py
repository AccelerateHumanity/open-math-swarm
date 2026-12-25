"""Independent small check: enumerate all split hyperplanes x(A)=mu of Delta(k,n) and keep those whose
two cells are positroids. A family of k-subsets is a positroid iff it is the intersection of the cyclically
shifted Schubert matroids given by its Grassmann necklace (Oh 2011)."""
from itertools import combinations
def positroid(B, k, n):
    neck = [min(sorted((x - i) % n for x in I) for I in B) for i in range(n)]
    env = {I for I in combinations(range(n), k)
           if all(all(a <= b for a, b in zip(neck[i], sorted((x - i) % n for x in I))) for i in range(n))}
    return env == B
for k in range(2, 6):
    for n in range(k + 1, 10):
        subs = list(combinations(range(n), k)); found = set()
        for s in range(1, n):
            for A in combinations(range(1, n), s):   # the side without element 0
                for mu in range(1, k):
                    if s < mu + 1 or n - s < k - mu + 1: continue
                    lev = {I: len(set(I) & set(A)) for I in subs}
                    P = {I for I in subs if lev[I] <= mu}; Q = {I for I in subs if lev[I] >= mu}
                    if positroid(P, k, n) and positroid(Q, k, n): found.add((frozenset(P), frozenset(Q)))
        assert 2 * len(found) == (k - 1) * n * (n - k - 1), (k, n, len(found))
        print(k, n, len(found))
