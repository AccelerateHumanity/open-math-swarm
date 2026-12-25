# Brute force: forests on [n] as acyclic parent functions. Checks Cayley's count, f_n(12)=f_n(21)=n!,
# and that every forest avoiding pi has an empty last layer (the inclusion used in the proof).
from itertools import product, permutations, combinations
from math import factorial
def forests(n):
    for p in product(range(-1, n), repeat=n):
        paths, ok = [], True
        for v in range(n):
            path = [v]
            while ok and p[path[-1]] >= 0:
                path.append(p[path[-1]])
                if len(path) > n: ok = False
            if not ok: break
            paths.append(path[::-1])
        if ok: yield p, paths
def contains(paths, pi):
    k = len(pi)
    for P in paths:
        for c in combinations(P, k):
            if all((c[i] < c[j]) == (pi[i] < pi[j]) for i in range(k) for j in range(k)): return True
    return False
def last_layer(p, n, pi):
    k = len(pi); m = n // k
    A = {v for v in range(n) if v // m == pi[0]}
    for i in range(1, k): A = {v for v in range(n) if v // m == pi[i] and p[v] in A}
    return A
N = 6
for n in range(1, N + 1):
    Fs = list(forests(n)); assert len(Fs) == (n + 1) ** (n - 1)
    for k in (2, 3):
        row = []
        for pi in permutations(range(k)):
            cnt = 0
            for p, paths in Fs:
                if not contains(paths, pi):
                    cnt += 1
                    if n >= k: assert not last_layer(p, n, pi)
            row.append(cnt)
            if k == 2: assert cnt == factorial(n)
        print(n, k, row)
