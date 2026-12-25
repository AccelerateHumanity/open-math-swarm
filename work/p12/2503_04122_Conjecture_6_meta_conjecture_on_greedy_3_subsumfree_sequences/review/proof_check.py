"""Independent check of the proof steps (sets of integers, no bitsets).
1. greedy sequence straight from the definition, compared with corrected and printed forms;
2. the exact witness recipes of Lean lemma `forced`, blocks K = 0..3;
3. `not_forced`: every sum of three distinct members, blocks 0..3 (translation-invariant ranges)."""
def greedy(d, g, N):
    a = [1, g, g + d]; two = {1+g, 1+g+d, 2*g+d}; three = {1+g+g+d}
    z = g + d + 1
    while z <= N:
        if z not in three:
            three |= {t + z for t in two if t + z <= N}
            two |= {x + z for x in a if x + z <= N}
            a.append(z)
        z += 1
    return a
def inA(d, g, z):
    m = 5*g + 2*d
    return z in (1, g) or g+d <= z <= 2*g+d or (z >= m and g+d-2 <= z % m <= 2*g+d-2)
def pair(L, U, t):
    assert 2*L+1 <= t <= 2*U-1
    return (L, t-L) if t <= L+U else (t-U, U)
def split(L, U, I, J, t):
    assert L+I <= t <= U+J
    return (L, t-L) if t <= L+J else (t-J, J)
def witness(d, g, z):
    m = 5*g+2*d; K, s = divmod(z, m)
    if s < g+d-2: K -= 1; s += m
    lo, hi = g+d, 2*g+d
    if K == 0:
        if z <= 3*g+d+1: return 1, g, z-1-g
        if z <= 4*g+2*d: return (1, *pair(lo, hi, z-1))
        if z <= 5*g+2*d-1: return (g, *pair(lo, hi, z-g))
        return (*pair(lo, hi-1, z-hi), hi)
    if s <= 3*g+d-1: return 1, g, K*m+s-1-g
    if s <= 4*g+2*d-1: u, v = split(lo, hi, lo-2, hi-2, s-1); return 1, u, K*m+v
    if s <= 5*g+2*d-2: u, v = split(lo, hi, lo-2, hi-2, s-g); return g, u, K*m+v
    return (*pair(lo, hi, s-(hi-2)), K*m+hi-2)
n1 = n2 = n3 = 0
for d in range(2, 16):
    for g in range(d+1, 2*d+9):
        m = 5*g+2*d; N = 7*m; a = greedy(d, g, N); S = set(a)
        ex = {1, g, 2*g+d-1, 2*g+d}
        R = [z for z in range(1, N+1) if z in ex or (z >= g+d and g+d-2 <= z % m <= 2*g+d-2)]
        P = {z for z in R if z in ex or z > g+d}
        assert a == R == [z for z in range(1, N+1) if inA(d, g, z)]
        assert S - P == {g+d}
        assert all((a[i+g+1]-a[i]) == m for i in range(g+3, len(a)-g-1)); n1 += 1
        for z in range(g+d+1, 4*m+g+d-2):
            if not inA(d, g, z):
                x, y, w = witness(d, g, z)
                assert x < y < w and x+y+w == z and all(inA(d, g, t) for t in (x, y, w)); n2 += 1
        if d <= 7 and g <= d+6:
            A = [z for z in range(1, 4*m) if inA(d, g, z)]
            for i, x in enumerate(A):
                for j in range(i+1, len(A)):
                    for w in A[j+1:]:
                        assert not inA(d, g, x+A[j]+w); n3 += 1
print("pairs", n1, "witnesses", n2, "triples", n3)
bad = []
for d in range(2, 9):
    for g in range(2, d+1):
        N = 7*(5*g+2*d)
        if greedy(d, g, N) != [z for z in range(1, N+1) if inA(d, g, z)]: bad.append((d, g))
print("outside hypotheses g<=d, form fails at (d,g):", bad)
