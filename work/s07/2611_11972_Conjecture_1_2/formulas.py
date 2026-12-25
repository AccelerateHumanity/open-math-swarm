# PSLQ of sharp sums against products of Riemann zeta values (plus MZV basis if needed)
import sys, itertools
sys.argv = [sys.argv[0], '200'] + []
exec(open('/home/user/open-math-swarm/work/s07/2611_11972_Conjecture_1_2/numerics.py').read().split("cases =")[0])
def zprods(w):
    # products zeta(n1)...zeta(nk), n_i>=2, with at most one even zeta power reduced to zeta(2)^j
    out = []
    def rec(rem, mn, cur):
        if rem == 0: out.append(tuple(cur)); return
        for n in range(mn, rem+1):
            if n >= 2: rec(rem-n, n, cur+[n])
    rec(w, 2, [])
    # keep products with even part only a single zeta(2)^j  (even zetas are rational multiples of pi powers)
    res = []
    for p in out:
        ev = [n for n in p if n % 2 == 0]
        if all(n == 2 for n in ev): res.append(p)
    return res
def zval(p):
    v = pari('1.0')
    for n in p: v *= pari('zeta(%d)' % n)
    return v
import json
for spec in sys.stdin.read().split():
    a, b, c = map(int, spec.split(','))
    idx = [(2, 1)]*a + [(1, 1)]*b + [(2, -1)]*c
    w = 2*a+b+2*c
    x = sharp(idx); P = zprods(w)
    v = pari.vector(len(P)+1, [x]+[zval(p) for p in P])
    rel = pari.lindep(v)
    resid = sum(rel[i]*v[i] for i in range(len(v)))
    ok = abs(resid) < pari('1e-150') and rel[0] != 0
    terms = ['%s*z%s' % (-rel[i+1]/rel[0], P[i]) for i in range(len(P)) if rel[i+1] != 0]
    print((a, b, c), 'w=%d' % w, 'zeta-products-only fit:' , ok, ' '.join(terms) if ok and max(len(str(abs(int(t)))) for t in rel) < 30 else 'coeffs too big / none')
