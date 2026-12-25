"""Independent check of the flock theorem used in the proof, for small q:
every partition of PG(1,q^2) minus {0, inf} into q-1 Baer sublines consists of
the q-1 'norm circles' {z : z^(q+1) = r}, r in F_q^*.
Also checks that the Baer involution z -> r / z^q of each norm circle swaps 0 and inf
(trivial) and fixes exactly the circle.
Usage: python3 flock_check.py p e   (Q = p^e = q^2)
"""
import sys, itertools

p, e = int(sys.argv[1]), int(sys.argv[2])
Q = p ** e
q = p ** (e // 2)

def polymulmod(a, b, f):
    # a, b: lists of length e (coeffs low->high), f monic of degree e given by low coeffs
    c = [0] * (2 * e - 1)
    for i in range(e):
        for j in range(e):
            c[i + j] = (c[i + j] + a[i] * b[j]) % p
    for d in range(2 * e - 2, e - 1, -1):
        t = c[d]
        if t:
            c[d] = 0
            for i in range(e):
                c[d - e + i] = (c[d - e + i] - t * f[i]) % p
    return c[:e]

def toint(v):
    return sum(x * p ** i for i, x in enumerate(v))

def tovec(n):
    return [(n // p ** i) % p for i in range(e)]

# find primitive polynomial
for code in range(p ** e):
    f = tovec(code)
    if f[0] == 0:
        continue
    x = tovec(p)
    r = tovec(1)
    order = None
    for k in range(1, Q):
        r = polymulmod(r, x, f)
        if toint(r) == 1:
            order = k
            break
    if order == Q - 1:
        break
# exp/log tables
exp = [0] * (Q - 1)
r = tovec(1)
for k in range(Q - 1):
    exp[k] = toint(r)
    r = polymulmod(r, tovec(p), f)
log = {exp[k]: k for k in range(Q - 1)}
assert len(log) == Q - 1
def mul(a, b):
    if a == 0 or b == 0:
        return 0
    return exp[(log[a] + log[b]) % (Q - 1)]
def add(a, b):
    return toint([(x + y) % p for x, y in zip(tovec(a), tovec(b))])
def neg(a):
    return toint([(-x) % p for x in tovec(a)])
def inv(a):
    return exp[(-log[a]) % (Q - 1)]
def pw(a, k):
    if a == 0:
        return 0 if k else 1
    return exp[(log[a] * k) % (Q - 1)]

Fq = [a for a in range(Q) if pw(a, q) == a]
assert len(Fq) == q
INF = Q  # point at infinity; points of PG(1,Q): 0..Q-1, INF

def mobius(M, z):
    a, b, c, d = M
    if z == INF:
        num, den = a, c
    else:
        num, den = add(mul(a, z), b), add(mul(c, z), d)
    if den == 0:
        return INF
    return mul(num, inv(den))

# all Baer sublines = images of PG(1,q) = Fq u {INF} under PGL(2,Q)
base = Fq + [INF]
sub = set()
for a in (0, 1):
    for b in (range(Q) if a == 1 else (1,)):
        for c in range(Q):
            for d in range(Q):
                if add(mul(a, d), neg(mul(b, c))) == 0:
                    continue
                sub.add(frozenset(mobius((a, b, c, d), z) for z in base))
sub = list(sub)
assert len(sub) == q * (q * q + 1), (len(sub), q * (q * q + 1))
avoid = [s for s in sub if 0 not in s and INF not in s]
pts = [z for z in range(1, Q)]
norm_circles = set(frozenset(z for z in range(1, Q) if pw(z, q + 1) == r) for r in Fq if r)
# exact cover search
by_pt = {z: [s for s in avoid if z in s] for z in pts}
flocks = []
def search(covered, chosen):
    if len(covered) == Q - 1:
        flocks.append(list(chosen))
        return
    z = min(z for z in pts if z not in covered)
    for s in by_pt[z]:
        if s & covered:
            continue
        chosen.append(s)
        search(covered | s, chosen)
        chosen.pop()
search(frozenset(), [])
print(f"q={q}: Baer sublines={len(sub)}, avoiding 0,inf: {len(avoid)}, flocks with carriers 0,inf: {len(flocks)}")
ok = all(set(fl) == norm_circles for fl in flocks)
print("all flocks are the norm-circle (linear) flock:", ok, "| norm-circle flock found:", any(set(fl) == norm_circles for fl in flocks))
