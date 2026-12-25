#!/usr/bin/env python3
"""Certificates for the intermediate range (Section 4 of the write-up).

  certs.py search OUT.json   find certificates (heuristic, not part of the proof)
  certs.py check  IN.json    verify them (this is the part the proof relies on)

All quantities are integers in units of 1/S; 'up' quantities are rounded up, 'dn' ones down.
"""
import json, sys
from math import isqrt, comb
from fractions import Fraction as F
S = 10**12
KS = (2, 3, 4, 5, 6, 8)
def cd(a, b): return -((-a) // b)
Q = [p for p in range(11, 998) if all(p % d for d in range(2, isqrt(p) + 1))]
assert len(Q) == 164

def moments():
    """upper bounds (units 10^-12) for Lambda, Lambda_{<=2}, Lambda_{>=3}, Gamma_{<=2}, Theta."""
    P = 10**24
    def run(weight, cap):
        # T[j][k] = sum over k-tuples with support size j (capped at 'cap') of 1/q_tau * prod_{p in supp} w(p)
        T = [[0]*9 for _ in range(cap + 1)]; T[0][0] = P
        for q in Q:
            N = [r[:] for r in T]
            for j in range(cap + 1):
                for k in range(9):
                    if T[j][k]:
                        for i in range(1, 9 - k):
                            N[min(j + 1, cap)][k + i] += cd(comb(k + i, i)*T[j][k], q**i*weight(q))
            T = N
        return T
    a = run(lambda q: q, 3); c = run(lambda q: 1, 3); h = run(isqrt, 1)
    u = P // 10**12
    return {k: (cd(a[1][k]+a[2][k]+a[3][k], u), cd(a[1][k]+a[2][k], u), cd(a[3][k], u),
                cd(c[1][k]+c[2][k], u), cd(h[1][k], u)) for k in KS}
MOM = moments()

MASKS = [(0,0),(1,0),(0,1),(1,1)]
c = lambda M: (1 if M[0] else 2)*(1 if M[1] else 4)
PAIRS = [(A, D) for A in MASKS for D in MASKS if not (A[0] and D[0]) and not (A[1] and D[1])]
def mu(A, D):
    m3 = F(1, 3); m5 = F(3, 5) if A[1] == D[1] == 0 else F(1, 5)
    return m3*m5

def delta(Nlo, Nhi, t):
    """cost delta(t) (up, units 1/S) of the cover of Lemma 5.10 of the paper; t in units 1/S."""
    tot = 0; tail = cd(30*S, Nlo)
    for i, q1 in enumerate(Q):
        if q1*q1 > Nhi: break
        for j in range(i + 1, len(Q)):
            q2 = Q[j]
            if q1*q2 > Nhi: break
            l, prod = 2, q1*q2
            for q in Q[j+1:]:
                if prod*q > Nhi: break
                prod *= q; l += 1
            if S*(q2 + (l-1)*q1) < t*q1*q2: break        # not active; l and 1/q2 only decrease
            c1 = cd(S, q1*q2) + tail
            if S*(q1+q2) < t*q1*q2 and l >= 3:
                c2 = 0
                for q3 in Q[j+1:]:
                    if q1*q2*q3 > Nhi: break
                    if S*(q2*q3 + q1*q3 + (l-2)*q1*q2) < t*q1*q2*q3: break
                    c2 += cd(S, q1*q2*q3) + tail
                    if c2 >= c1: break
                c1 = min(c1, c2)
            tot += c1
    return tot

class Interval:
    def __init__(s, Nlo, Nhi, w, thresholds):
        """w = omega in units of 1/S"""
        s.Nlo, s.Nhi, s.w = Nlo, Nhi, w
        s.sq = isqrt(Nlo)              # sqrt(N) >= sq
        s.sB = isqrt(Nlo*S*S//4)       # B/N <= 2/sqrt(N) <= S/sB   (sB = floor(S*sqrt(Nlo)/2))
        s.invB = cd(S*S, s.sB)         # upper bound for B/N, units 1/S
        s.binf = 0
        while 1009**(s.binf+1) <= Nhi: s.binf += 1
        s.bQ, p = 0, Q[0]
        while p <= Nhi: s.bQ += 1; p *= Q[s.bQ]
        s.cov = [(t, delta(Nlo, Nhi, t)) for t in thresholds]
        assert all(t >= 130*S//1000 for t in thresholds)
        s.pp = {P: s.params(*P) for P in PAIRS}
    def chi(s, M): return (cd(15*s.w, 8) if M == (0,0) else 0) + cd(30*S, s.Nlo)
    def chiU(s, M):
        if M in ((0,1),(1,1)): return cd(60*S, c(M)*s.Nlo)
        return cd(15*s.invB + cd(90*S, s.Nlo), c(M))
    def rho(s, M):
        assert s.chi(M) < S; return cd(S*S, S - s.chi(M))
    def rhoU(s, M):
        assert s.chi(M) + s.chiU(M) < S; return cd(S*S, S - s.chi(M) - s.chiU(M))
    def phi(s, r): return cd(r, 7) + cd(30*r, s.Nlo)
    def eta(s, r): return cd(r*s.binf, 1009) + cd(30*(s.bQ + s.binf)*r, s.Nlo)
    def lam(s, D): return cd(s.rhoU(D)*(15*s.invB + cd(60*S, s.Nlo)), c(D)*S)
    def kappa(s, D):
        r = s.rhoU(D)
        return S - s.phi(r) - cd(r*(15*s.invB + cd(90*S, s.Nlo)), c(D)*S)
    def xi(s, even, M, r, k):
        L, L2, L3, G, T = MOM[k]
        g = (2 if even else 1)*(3 if M[0] else 1)*(5 if M[1] else 1)
        b1 = F(L2) + F(30*G, s.Nlo) + F(30*L3, g*c(M))
        b2 = F(L) + F(30*T, s.sq)
        m = min(b1, b2)*r/S
        return cd(m.numerator, m.denominator)*(S//10**12)
    def params(s, A, D):
        rO, rU = s.rho(A), s.rhoU(D); near = D[0] == 0
        p = dict(rO=rO, rU=rU, phiA=s.phi(rO))
        p['psiX'] = 4*s.eta(rO) + (cd(248*rO, s.Nlo) if near else 0)
        psiY = 4*s.eta(rU) + (cd(120*rU, c(D)*s.Nlo) if near else 0)
        x1 = {k: s.xi(True, D, rU, k) for k in KS}
        p['xO'] = {k: s.xi(False, A, rO, k) for k in KS}
        if near: x2, psiY2 = x1, psiY
        else:
            Dm = (0,0) if D == (1,0) else (1,0)
            l, rm = s.lam(D), s.rho(Dm); assert s.phi(rm) < S
            x2 = {k: x1[k] + cd(l*s.xi(True, Dm, rm, k), S - s.phi(rm)) for k in KS}
            psiY2 = psiY + l
        p['kap'] = {1: s.kappa(D), 2: S}; p['psiY'] = {1: psiY, 2: psiY2}; p['xU'] = {1: x1, 2: x2}
        return p
    def H(s, p, a, step):
        """lower bound for the value of a step at level a"""
        i, kind, par = step[0], step[1], step[2]
        a1 = a if i == 1 else a - p['phiA']
        if a1 <= 0: return 0
        if kind == 'X':
            k = par
            if a1 <= p['psiX']: return 0
            z = (a1 - p['psiX'])*S//p['rO']
            if z <= 0: return 0
            return max(0, p['kap'][i] - cd(4**k*p['xU'][i][k]*S**k, z**k))
        if kind == 'Y':
            k, r = par, step[3]
            if r <= 0 or p['xO'][k]*S**k > a1*r**k: return 0
        elif kind == 'C':
            r, d = s.cov[par]
            if cd(p['rO']*d, S) >= a1: return 0
        else: raise ValueError
        return max(0, p['kap'][i] - p['psiY'][i] - cd(4*p['rU']*r, S))
    def check_chain(s, P, eps, steps):
        a, p = eps, s.pp[P]
        if not 0 < eps <= S: return False
        for st in steps: a = min(S, s.H(p, a, st) + eps)
        return a == S
    def budget(s, eps):
        """upper bound for left side of (4.8), eps in the order of PAIRS"""
        t = F(0)
        for P, e in zip(PAIRS, eps):
            m = mu(*P)
            if P == ((0,0),(0,0)): m -= F(s.w, S)
            t += m*e
        t += 4*s.invB + F(104*S, s.Nlo)
        return cd(t.numerator, t.denominator)
    # -------- heuristic search
    def best(s, p, a):
        c_ = []
        for i in (1, 2):
            a1 = a if i == 1 else a - p['phiA']
            if a1 <= 0: continue
            for k in KS:
                c_.append([i, 'X', k])
                r = int(S*(p['xO'][k]/a1)**(1/k)*(1 + 1e-12)) + 2
                c_.append([i, 'Y', k, r])
            for j in range(len(s.cov)): c_.append([i, 'C', j])
        return max(c_, key=lambda st: s.H(p, a, st))
    def chain(s, P, eps):
        a, p, out = eps, s.pp[P], []
        while a < S and len(out) < 80:
            st = s.best(p, a); b = min(S, s.H(p, a, st) + eps)
            if b <= a + S//10**6: return None
            a = b; out.append(st)
        return out if a == S else None
    def minimal(s, P):
        lo, hi = 0, S//2
        if s.chain(P, hi) is None: return None
        while hi - lo > S//10**5:
            m = (lo + hi)//2
            if s.chain(P, m) is None: lo = m
            else: hi = m
        return hi, s.chain(P, hi)

# ---------- prime counts: Chebyshev bounds with exact logarithms
from math import log
L2_LO, L2_HI = F(6931471803, 10**10), F(6931471808, 10**10)
def log_up(n):    # rational upper bound for log n
    e = 1
    while 2**e < n**64: e += 1 if e > 64*n.bit_length() - 70 else max(1, 64*(n.bit_length()-1) - e)
    return F(e, 64)*L2_HI
def log_dn(n):
    e = 64*(n.bit_length()-1)
    while 2**(e+1) <= n**64: e += 1
    return F(e, 64)*L2_LO
def omega_limits(Nlo, Nhi):
    """(largest omega allowed by (4.4),(4.5)), and whether (4.6) holds"""
    h, sq = Nlo//2, isqrt(Nlo)
    th1 = (L2_LO - log_up(h+1)/h)/log_up(Nhi//2)
    th2 = (2*L2_LO - 2*log_up(Nlo+1)/Nlo)/log_up(Nhi)
    beta = L2_HI/(4*log_dn(Nlo//32)) + F(1, isqrt(8*Nlo))
    w1 = th1 - F(1, sq) - F(2, Nlo)
    w2 = th2 - beta
    ok3 = 2*F(cd(S*S, isqrt(Nlo*S*S//4)), S) + F(4, Nlo) + beta <= th1
    return min(w1, w2), ok3

if __name__ == '__main__' and sys.argv[1] == 'try':
    for a in sys.argv[2:]:
        Nlo, Nhi, *w = a.split(','); Nlo, Nhi = int(Nlo), int(Nhi)
        lim, ok = omega_limits(Nlo, Nhi)
        ww = int(float(w[0])*S) if w else int(lim*10**4)*S//10**4
        th = [S*t//1000 for t in range(130, 260, 4)] if Nlo < 2*10**5 else []
        I = Interval(Nlo, Nhi, ww, th)
        r = [I.minimal(P) for P in PAIRS]
        if None in r: print(a, float(lim), 'chain fail'); continue
        print(Nlo, Nhi, 'lim %.4f'%float(lim), ok, 'omega', ww/S, 'budget', I.budget([x[0] for x in r])/S, 'eps', ['%.4f'%(x[0]/S) for x in r], sum(len(x[1]) for x in r), flush=True)

# ---------- the certificate file
def build(Nlo, Nhi, wcap=None):
    lim, ok = omega_limits(Nlo, Nhi)
    if not ok: return None
    w = int(lim*10**4)*S//10**4
    th = [S*t//1000 for t in range(130, 260, 4)] if Nlo < 2*10**5 else []
    I = Interval(Nlo, Nhi, w, th)
    r = [I.minimal(P) for P in PAIRS]
    if None in r or I.budget([x[0] for x in r]) > w: return None
    return dict(Nlo=Nlo, Nhi=Nhi, omega=w, thresholds=th,
                chains=[dict(eps=x[0], steps=x[1]) for x in r])

def check_interval(rec):
    Nlo, Nhi, w = rec['Nlo'], rec['Nhi'], rec['omega']
    ok = 60000 <= Nlo < Nhi
    lim, ok3 = omega_limits(Nlo, Nhi)
    ok &= ok3 and F(w, S) <= lim                                     # (4.4)-(4.6)
    ok &= 10*w <= 1999*S//1000 and w*isqrt(Nlo) >= 10*S and w*(Nlo//2) >= 65*S      # (4.3)
    I = Interval(Nlo, Nhi, w, rec['thresholds'])
    p = 1
    for q in Q[:I.bQ+1]: p *= q
    ok &= Nhi < p and Nhi < 1009**(I.binf+1)                          # (4.2)
    ok &= len(rec['chains']) == 9
    good = [I.check_chain(P, ch['eps'], ch['steps']) for P, ch in zip(PAIRS, rec['chains'])]
    b = I.budget([ch['eps'] for ch in rec['chains']])
    ok &= all(good) and b <= w
    print(f"[{Nlo}, {Nhi}] omega={w/S:.4f} (limit {float(lim):.5f}) bQ={I.bQ} binf={I.binf} chains {sum(good)}/9 "
          f"steps {sum(len(ch['steps']) for ch in rec['chains'])} budget {b/S:.6f} {'ok' if ok else 'FAIL'}")
    return bool(ok)

if __name__ == '__main__' and sys.argv[1] == 'search':
    out, Nlo, END = [], 60000, 2**84
    while Nlo < END:
        for f in (2**16, 2**12, 2**10, 2**8, 64, 16, 8, 4, 2, 1.5, 1.25, 1.1, 1.05, 1.02):
            r = build(Nlo, min(END, int(Nlo*f)))
            if r: break
        else: sys.exit(f'stuck at {Nlo}')
        print(r['Nlo'], r['Nhi'], r['omega']/S, flush=True); out.append(r); Nlo = r['Nhi']
    json.dump(out, open(sys.argv[2], 'w'), separators=(',', ':'))
if __name__ == '__main__' and sys.argv[1] == 'check':
    recs = json.load(open(sys.argv[2]))
    ok = recs[0]['Nlo'] == 60000 and recs[-1]['Nhi'] == 2**84 and all(a['Nhi'] == b['Nlo'] for a, b in zip(recs, recs[1:]))
    ok = all([check_interval(r) for r in recs]) and ok
    print('ALL CHECKS PASSED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
