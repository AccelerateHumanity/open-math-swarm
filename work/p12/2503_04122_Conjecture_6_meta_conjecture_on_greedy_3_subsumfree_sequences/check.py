"""Greedy S_{1,g,g+d} versus the characterization of Conjecture 6 (z >= g+d), big-int bitsets.
Also checks that the printed form (z > g+d) differs exactly at z = g+d."""
def greedy(d, g, N):
    one = two = three = 0
    mask = (1 << (N + 1)) - 1
    S = []
    def add(x):
        nonlocal one, two, three
        three |= (two << x) & mask
        two |= (one << x) & mask
        one |= 1 << x
        S.append(x)
    for x in (1, g, g + d): add(x)
    for n in range(g + d + 1, N + 1):
        if not (three >> n) & 1: add(n)
    return S
pairs = 0
for d in range(2, 31):
    for g in list(range(d + 1, 3 * d + 6)) + [5 * d, 10 * d]:
        m = 5 * g + 2 * d; N = 8 * m
        S = set(greedy(d, g, N))
        ex = {1, g, 2*g+d-1, 2*g+d}
        res = lambda z: g + d - 2 <= z % m <= 2 * g + d - 2
        fixed = {z for z in range(1, N+1) if z in ex or (z >= g+d and res(z))}
        printed = {z for z in range(1, N+1) if z in ex or (z > g+d and res(z))}
        assert S == fixed, (d, g)
        assert S - printed == {g + d} and printed <= S, (d, g)
        L = sorted(S)
        assert all(L[i+g+1] == L[i] + m for i in range(g+3, len(L)-g-1)), (d, g)
        pairs += 1
print("pairs checked:", pairs, "no failure of the corrected form")
