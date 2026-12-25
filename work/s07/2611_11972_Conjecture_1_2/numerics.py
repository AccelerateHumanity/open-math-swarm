# Numerical test of Conjecture 1.2 of arXiv:2611.11972 using PARI (cypari2).
# Paper convention: zeta(k;eps) = sum_{0<n1<...<nr} prod eps_j^{n_j} / n_j^{k_j}.
# PARI polylogmult / zetamult use n1>...>nr, so lists are reversed.
import sys, itertools, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
PREC = int(sys.argv[1]) if len(sys.argv) > 1 else 80
pari.set_real_precision(PREC)

def euler(idx):  # idx: list of (k, sign)
    s = [k for k, e in idx][::-1]; z = [e for k, e in idx][::-1]
    if all(e == 1 for e in z):
        return pari('zetamult(%s)' % s)
    return pari('polylogmult(%s,%s)' % (s, z))

def sharp(idx):
    r = len(idx); tot = 0
    for ops in itertools.product([0, 1], repeat=r-1):  # 1 = merge
        q = [list(idx[0])]
        for j, o in enumerate(ops):
            k, e = idx[j+1]
            if o: q[-1][0] += k; q[-1][1] *= e
            else: q.append([k, e])
        tot += 2**len(q) * euler([tuple(x) for x in q])
    return tot

def comps23(w):
    if w == 0: return [[]]
    out = []
    for p in (2, 3):
        if w >= p: out += [[p] + c for c in comps23(w-p)]
    return out

def basis(w):
    return [(c, pari('zetamult(%s)' % c)) for c in comps23(w)]

def test(a, b, c):
    idx = [(2, 1)]*a + [(1, 1)]*b + [(2, -1)]*c
    w = 2*a + b + 2*c
    x = sharp(idx); B = basis(w)
    v = pari.vector(len(B)+1, [x] + [y for _, y in B])
    rel = pari.lindep(v)
    res = (pari('norml2')(rel), abs(pari('Vec')(rel)*pari('mattranspose')(v)) if False else None)
    resid = sum(rel[i]*v[i] for i in range(len(v)))
    print((a, b, c), 'w=%d' % w, 'dim=%d' % len(B), 'val=%s' % pari('precision(%s,20)' % x))
    print('   rel=', rel, ' resid=', pari('precision(%s,5)' % resid), ' maxcoef digits=', max(len(str(abs(int(t)))) for t in rel))
    sys.stdout.flush()

cases = [tuple(map(int, s.split(','))) for s in sys.argv[2:]]
for a, b, c in cases: test(a, b, c)
