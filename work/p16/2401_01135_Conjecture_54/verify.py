"""Numerical check of Conjecture 54 of arXiv:2401.01135 (and of the stronger
statement proved in writeup.md): for a weakly regular bent f: F_q -> F_p and
C_f = {(a f(x) + Tr(bx) + c)_x}, for EVERY weight w the number of weight-w
codewords of C_f whose support contains x0 does not depend on x0, and the number
of weight-3 codewords of C_f^perp whose support contains x0 does not depend on x0.
"""
import itertools, sys, cmath
import numpy as np

def find_field(p, e):
    # find a primitive polynomial x^e + c_{e-1}x^{e-1} + ... + c_0 over F_p
    q = p ** e
    for coeffs in itertools.product(range(p), repeat=e):
        if coeffs[0] == 0:
            continue
        # multiplication by x on vectors
        def mulx(v):
            top = v[e - 1]
            w = [0] + v[:e - 1]
            return [(w[i] - top * coeffs[i]) % p for i in range(e)]
        v = [1] + [0] * (e - 1)
        seen = 0
        powers = []
        for k in range(q - 1):
            powers.append(tuple(v))
            v = mulx(v)
            if v == [1] + [0] * (e - 1) and k < q - 2:
                break
        if len(powers) == q - 1 and len(set(powers)) == q - 1:
            return powers
    raise ValueError

def setup(p, e):
    q = p ** e
    powers = find_field(p, e)
    enc = lambda v: sum(v[i] * p ** i for i in range(e))
    dec = [tuple((n // p ** i) % p for i in range(e)) for n in range(q)]
    log = {}
    exp = [enc(v) for v in powers]
    for k, n in enumerate(exp):
        log[n] = k
    def mul(a, b):
        if a == 0 or b == 0:
            return 0
        return exp[(log[a] + log[b]) % (q - 1)]
    def add(a, b):
        return enc([(x + y) % p for x, y in zip(dec[a], dec[b])])
    def smul(c, a):
        return enc([(c * x) % p for x in dec[a]])
    def pw(a, n):
        if a == 0:
            return 0 if n > 0 else 1
        return exp[(log[a] * n) % (q - 1)]
    def tr(a):
        s = 0
        for i in range(e):
            s = add(s, pw(a, p ** i))
        return dec[s][0]  # trace lies in prime field = constant coordinate
    MUL = np.array([[mul(a, b) for b in range(q)] for a in range(q)])
    ADD = np.array([[add(a, b) for b in range(q)] for a in range(q)])
    TR = np.array([tr(a) for a in range(q)])
    SM = np.array([[smul(c, a) for a in range(q)] for c in range(p)])
    return dict(p=p, e=e, q=q, exp=exp, log=log, MUL=MUL, ADD=ADD, TR=TR, SM=SM, pw=pw)

def walsh_check(F, f):
    p, q = F['p'], F['q']
    z = np.exp(2j * np.pi / p)
    TRX = F['TR'][F['MUL']]  # TRX[b,x] = Tr(bx)
    W = (z ** ((f[None, :] - TRX) % p)).sum(axis=1)
    mag = np.abs(W)
    if not np.allclose(mag, np.sqrt(q)):
        return None
    # weakly regular: W(b)/ zeta^{f*(b)} = same constant u
    us = set()
    fstar = np.zeros(q, dtype=int)
    for b in range(q):
        ok = False
        for k in range(p):
            u = W[b] / z ** k
            # u must be +-sqrt(p*)^e, i.e. real or purely imaginary times sqrt(q)
            cand = np.round(u / np.sqrt(q), 6)
            if abs(cand.imag) < 1e-6 and abs(abs(cand.real) - 1) < 1e-6:
                us.add(('r', round(cand.real))); fstar[b] = k; ok = True; break
            if abs(cand.real) < 1e-6 and abs(abs(cand.imag) - 1) < 1e-6:
                us.add(('i', round(cand.imag))); fstar[b] = k; ok = True; break
        if not ok:
            return None
    if len(us) != 1:
        return 'not weakly regular'
    return us.pop(), fstar

def check(F, f, name):
    p, q = F['p'], F['q']
    wr = walsh_check(F, f)
    if wr is None or wr == 'not weakly regular':
        print(name, 'skip:', wr); return
    TRX = F['TR'][F['MUL']]
    # all codewords
    words = []
    for a in range(p):
        for b in range(q):
            base = (a * f + TRX[b]) % p
            for c in range(p):
                words.append((base + c) % p)
    Wd = np.array(words)
    nz = Wd != 0
    wts = nz.sum(axis=1)
    ok = True
    summary = {}
    for w in sorted(set(wts.tolist())):
        if w == 0:
            continue
        cnt = nz[wts == w].sum(axis=0)
        summary[w] = (int((wts == w).sum()), sorted(set(cnt.tolist())))
        if len(set(cnt.tolist())) != 1:
            ok = False
    dmin = min(w for w in summary)
    # dual weight 3 count through each x0
    ADD, SM = F['ADD'], F['SM']
    neg = SM[p - 1]
    dual3 = []
    for x0 in range(q):
        tot = 0
        for x1 in range(q):
            if x1 == x0:
                continue
            d = ADD[x1, neg[x0]]
            df = (f[x1] - f[x0]) % p
            for mu in range(2, p):
                x2 = ADD[x0, SM[mu, d]]
                if f[x2] == (f[x0] + mu * df) % p:
                    tot += 1
        assert tot % 2 == 0
        dual3.append(tot // 2)
    ok3 = len(set(dual3)) == 1
    print(f"{name}: p={p} e={F['e']} sign={wr[0]} d={dmin} "
          f"C_f all weight classes 1-designs: {ok}; dual weight-3 blocks/point: {sorted(set(dual3))} -> {ok3}")
    print("   weights (count, blocks-through-point):", summary)
    return ok and ok3

def main():
    results = []
    cases = [(3, 2), (3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2)]
    rng = np.random.default_rng(1)
    for p, e in cases:
        F = setup(p, e)
        q = F['q']; pw = F['pw']; MUL = F['MUL']; TR = F['TR']; ADD = F['ADD']
        g = F['exp'][1]
        fams = []
        for a in [1, g]:
            fams.append((f"Tr({'w' if a != 1 else ''}x^2)", np.array([TR[MUL[a, pw(x, 2)]] for x in range(q)])))
        if p == 3 and e in (3, 4, 5):
            for k in range(3, 2 * e, 2):
                from math import gcd
                if gcd(k, e) == 1:
                    n = (3 ** k + 1) // 2
                    fams.append((f"Tr(x^{n}) (Coulter-Matthews k={k})", np.array([TR[pw(x, n)] for x in range(q)])))
        if p == 3 and e == 4:
            n = 3 ** 3 + 3 ** 2 - 3 + 1
            fams.append(("Tr(x^34+x^2) (Example 53)", np.array([TR[ADD[pw(x, n), pw(x, 2)]] for x in range(q)])))
        # non-homogeneous weakly regular bent: f(x+t) + Tr(sx) + c for random t,s,c, applied to the last family
        name0, f0 = fams[-1]
        t, s, c = rng.integers(1, q), rng.integers(1, q), rng.integers(0, p)
        f1 = np.array([(f0[ADD[x, t]] + TR[MUL[s, x]] + c) % p for x in range(q)])
        fams.append((f"shift of {name0}", f1))
        for name, f in fams:
            r = check(F, f, name)
            results.append(r)
    print("ALL OK" if all(r is not False for r in results) else "FAILURE")

main()
