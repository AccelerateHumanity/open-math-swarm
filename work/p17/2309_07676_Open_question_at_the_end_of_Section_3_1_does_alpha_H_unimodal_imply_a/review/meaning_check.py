"""Independent check: triples parsed from solution.lean, paper definitions applied literally (bitmasks)."""
import re, os
from itertools import combinations as C
from math import comb
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "solution.lean")).read()
def triples(name):
    body = re.search(r"def %s : .*?:=\n(.*?)\n\n" % name, src, re.S).group(1)
    return [tuple(map(int, t)) for t in re.findall(r"\{(\d+), (\d+), (\d+)\}", body)]
def build(n, m, T):
    return ({0} | {1 << v for v in range(n)} | {1 << a | 1 << b for a, b in C(range(m), 2)}
            | {1 << a | 1 << b | 1 << c for a, b, c in T})
def closed(H, n): return all(X ^ (1 << v) in H for X in H for v in range(n) if X >> v & 1) and all(1 << v in H for v in range(n))
def up(H, n): return H | {X | 1 << p for X in H for p in range(n)}
def up_eq1(H, X, n): return X == 0 or any(X >> v & 1 and X ^ (1 << v) in H for v in range(n))  # formula (1)
def alpha(H, n):
    a = [0] * (n + 2)
    for X in H: a[bin(X).count("1")] += 1
    return a
def uni(a): return any(all(a[i] <= a[i+1] for i in range(m)) and all(a[i] >= a[i+1] for i in range(m, len(a)-1)) for m in range(len(a)))
def literal(a):  # the misprinted second condition, m >= i < j
    N = len(a)
    return any(all(a[i] <= a[j] for j in range(m+1) for i in range(j)) and all(a[i] >= a[j] for i in range(m+1) for j in range(i+1, N)) for m in range(N))
def show(s, a): print(s, [x for x in a if x], "unimodal", uni(a), "| misprinted def", literal(a))
T8, T10 = triples("T8"), triples("T10"); print(len(set(T8)), len(set(T10)))
H = build(51, 8, T8); assert closed(H, 51); U = up(H, 51); assert closed(U, 51) and all(up_eq1(H, X, 51) for X in U)
show("A: H", alpha(H, 51)); show("A: H^up", alpha(U, 51))
K = build(122, 10, T10); assert closed(K, 122); H = up(K, 122); assert closed(H, 122); U = up(H, 122)
show("B: K", alpha(K, 122)); show("B: H=K^up", alpha(H, 122)); show("B: H^up", alpha(U, 122))
# point replacement for A fails: ab face, aw and bw not faces
A = build(51, 8, T8); print("A: 01 face", 3 in A, "| 0w,1w faces", (1 | 1 << 50) in A, (2 | 1 << 50) in A)
# paper's claim: implication holds for J(n,m,3)
bad = [(n, m) for m in range(3, 41) for n in range(m, 3000)
       if uni([1, n, comb(m,2), comb(m,3), 0]) and not uni([1, n, comb(n,2), comb(m,3)+comb(m,2)*(n-m), comb(m,4)+comb(m,3)*(n-m), 0])]
print("J(n,m,3) violations, m<=40, n<3000:", bad[:5], len(bad))
