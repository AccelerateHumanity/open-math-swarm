"""Independent check, directly in Z_80 (no reduction mod 16): the set A has 65 elements, and
no multiset of size 5 has all nonempty subset sums in A. Also the version with 5 distinct
elements is implied. Enumerates multisets a1<=...<=ad, extending while all sums stay in A."""
def largest(N, A):
    A = set(A); best = 0; nodes = 0
    def rec(start, sums, k):
        nonlocal best, nodes
        nodes += 1; best = max(best, k)
        for a in range(start, N):
            if a in A:
                new = {a} | {(s + a) % N for s in sums}
                if new <= A: rec(a, sums | new, k + 1) if k < 8 else None
    rec(0, frozenset(), 0)
    return best, nodes
def show(N, d, A):
    b, n = largest(N, A)
    print(f"N={N} d={d} |A|={len(A)} bound={(d-1)*N/d} largest cube dimension in A={b} (cap 9) nodes={n}")
show(80, 5, [x for x in range(80) if x % 16 not in (0, 4, 12)])
show(80, 5, [x for x in range(80) if x % 5])
show(72, 8, [x for x in range(72) if x not in (0,6,24,30,36,42,48,66)]) if __import__('sys').argv[1:] else None
