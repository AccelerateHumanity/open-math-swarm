"""Brute-force check of the (a,-1) order table, straight from the definitions."""
from math import lcm

N = 60


def order(a, m):
    """(period, number of zeros in one period) of U_n = a U_{n-1} - U_{n-2} mod m, m > 1."""
    x, y, p, z = 0, 1, 0, 0
    while True:
        z += x == 0
        x, y = y, (a * y - x) % m
        p += 1
        if (x, y) == (0, 1):
            return p, z


for a in range(-15, 16):
    cache = {}

    def get(m):
        if m not in cache:
            cache[m] = order(a, m)
        return cache[m]

    bad = []
    for m in range(2, N):
        for n in range(m, N):
            L = lcm(m, n)
            ok = get(L)[1] == max(get(m)[1], get(n)[1])
            if a % 2 or (m % 2 and n % 2):
                assert ok, (a, m, n)          # the proved positive part
            if not ok:
                bad.append((m, n))
    for m, (p, z) in cache.items():
        assert z in (1, 2)
        if a % 2 or m % 2:
            assert (z == 1) == (p % 2 == 1)   # key lemma
    assert (not bad) == (a % 2 == 1 or a in (0, 2))   # characterisation
    if a % 2 == 0 and a not in (0, 2):
        n = abs(a - 1)
        assert (get(2)[1], get(n)[1], get(2 * n)[1]) == (1, 2, 1)
    print(a, "failures:", len(bad), bad[:3])
print("order(-2,3), order(-2,6) =", order(-2, 3), order(-2, 6))
print("all assertions passed")
