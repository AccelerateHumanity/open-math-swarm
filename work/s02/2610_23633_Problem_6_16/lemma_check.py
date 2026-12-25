"""Numerical check of the key lemma of the proof on the q = 3 solution found by search2:
for X in B_i the tangent t_X meets l_j (j != i) in sigma_j(l_i cap l_j), where sigma_j is the
Baer involution of l_j fixing B_j. Usage: python3 lemma_check.py 3 2 < solution line"""
import sys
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

line = sys.stdin.read()
import re
blocks = [[tuple(int(t) for t in m.groups()) for m in re.finditer(r"\((\d+),(\d+),(\d+)\)", b)] for b in re.findall(r"\[([^\]]*)\]", line)]
def dot(a, b):
    s = 0
    for x, y in zip(a, b): s = add(s, mul(x, y))
    return s
def norm(v):
    for x in v:
        if x: 
            iv = inv(x); return tuple(mul(iv, y) for y in v)
def cross(a, b):
    return norm((add(mul(a[1], b[2]), neg(mul(a[2], b[1]))), add(mul(a[2], b[0]), neg(mul(a[0], b[2]))), add(mul(a[0], b[1]), neg(mul(a[1], b[0])))))
allpts = set(norm((x, y, z)) for x in range(Q) for y in range(Q) for z in range(Q) if (x, y, z) != (0, 0, 0))
S = set(P for B in blocks for P in B)
lines_ = [cross(B[0], B[1]) for B in blocks]
def onl(P, L): return dot(P, L) == 0
def meet(L, M): return cross(L, M)
# Baer involution of l_j fixing B_j: parametrise l_j by a basis u, v (points of B_j as vectors u, v, u+v? )
def sigma(j, P):
    B = blocks[j]; u, v = B[0], B[1]
    # B_j = {<u + lam v>} with lam in a coset c*F_q, find c from third point
    w = B[2]
    # w = a u + b v ; solve
    for a in range(Q):
        for b in range(Q):
            if norm(tuple(add(mul(a, x), mul(b, y)) for x, y in zip(u, v))) == w and a and b:
                c = mul(b, inv(a)); break
        else: continue
        break
    vv = tuple(mul(c, y) for y in v)
    # now B_j = {<u + lam vv>: lam in F_q} u {<v>}; sigma: <a u + b vv> -> <a^q u + b^q vv>
    for a in range(Q):
        for b in range(Q):
            if (a or b) and norm(tuple(add(mul(a, x), mul(b, y)) for x, y in zip(u, vv))) == P:
                return norm(tuple(add(mul(pw(a, q), x), mul(pw(b, q), y)) for x, y in zip(u, vv)))
ok = True
for i, B in enumerate(blocks):
    for X in B:
        tang = []
        for P in allpts:
            if P == X: continue
            L = cross(X, P)
            if sum(1 for R in S if onl(R, L)) == 1 and L not in tang: tang.append(L)
        assert len(tang) == 1, len(tang)
        t = tang[0]
        for j in range(len(blocks)):
            if j == i: continue
            Z = meet(t, lines_[j]); Y = meet(lines_[i], lines_[j])
            if sigma(j, Y) != Z: ok = False
print("blocks:", len(blocks), "lemma sigma_j(l_i cap l_j) = t_X cap l_j holds for all X, j:", ok)
