"""Independent recheck (review, PROOF part) of arXiv:2405.14635 Conj. 3.11 and of each step of the proof."""
from itertools import combinations_with_replacement as cwr, groupby
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import factorial as f, prod
def parts(m, mx=None):
    mx = mx or m
    if m == 0: yield (); return
    for a in range(min(m, mx), 0, -1):
        for r in parts(m-a, min(a, m-a) or 1): yield (a,)+r
def W(l): return prod(f(c) for c in Counter(l).values())
def multin(xs):
    r = f(sum(xs))
    for x in xs: r //= f(x)
    return r
def conj(m, d, l):
    c = Counter(l); k = len(l)
    return F(m+d*k, m+d)*F(1, m+d+1)*multin([m+d+1-k]+[c[i] for i in range(1, m+1)])
def le(m, d, l): return F((d+1)*f(m+d), f(m+d+1-len(l))*W(l))
main = step1 = step2 = below = belowfail = 0
for m in range(1, 9):
    for n in range(1, (m+6 if m <= 6 else m+3)):
        ex = defaultdict(int); wc = Counter()
        for x in cwr(range(1, n+2), m):
            l = tuple(sorted((len(list(g)) for _, g in groupby(x)), reverse=True))
            D = max(0, max(x[j]-(j+1) for j in range(m)))
            ex[l, D] += 1
            a = [0]*(n+2)
            for v in x: a[v] += 1
            pre = [0]
            for v in a[1:]: pre.append(pre[-1]+v)
            for d in range(0, n+2-m):       # m+d <= n+1
                assert (D <= d) == all(pre[t] >= t-d for t in range(m+d+1)); step1 += 1
        for l in parts(m):
            for d in range(0, n+3):
                if n >= d+m-1:
                    assert ex[l, d] == conj(m, d, l), (m, n, d, l); main += 1
                    assert sum(ex[l, e] for e in range(d+1)) == le(m, d, l); step2 += 1
                else:
                    below += 1; belowfail += ex[l, d] != conj(m, d, l)
print("conjecture cases ok", main, "| cumulative ok", step2, "| step-1 equivalences ok", step1)
print("outside hypothesis: cases", below, "formula differs in", belowfail)
print("paper example Krew_{0,1,2;3}(2,1):", [str(conj(3, d, (2,1))) for d in range(3)], "(3,5,4 in paper; d=2 is n=3<4)")
