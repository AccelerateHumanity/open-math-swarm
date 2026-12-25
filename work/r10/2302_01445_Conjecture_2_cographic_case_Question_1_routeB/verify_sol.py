# Independent check of orders printed as "SOL n u-v u-v ..." (positions 0,2,4.. in A, 1,3,.. in B)
import sys
def conn(n, edges):
    p = list(range(n))
    def f(x):
        while p[x] != x: x = p[x]
        return x
    c = n
    for u, v in edges:
        a, b = f(u), f(v)
        if a != b: p[a] = b; c -= 1
    return c == 1
def is_tree(n, edges): return len(edges) == n - 1 and conn(n, edges)
ok = 0
for line in sys.stdin:
    if not line.startswith('SOL'): continue
    t = line.split(); n = int(t[1]); seq = [tuple(map(int, x.split('-'))) for x in t[2:]]
    m = len(seq); assert m == 2 * (n - 1)
    assert is_tree(n, seq[0::2]) and is_tree(n, seq[1::2])
    def stable(i, last_taken, S):
        if i == m:
            rest = [seq[j] for j in range(m) if j not in S]
            assert conn(n, rest), ("FAIL", line, S); return
        stable(i + 1, False, S)
        if not last_taken: stable(i + 1, True, S | {i})
    stable(0, False, frozenset()); ok += 1
print("verified", ok)
