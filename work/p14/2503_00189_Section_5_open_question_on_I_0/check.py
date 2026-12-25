"""Random maximal I_0-free 2->1 hypergraphs: each head e gets a full star or a triangle of tail pairs.
Brute-force: is each one properly 3-colourable, and how many need 3 colours?"""
import random, itertools
from pysat.solvers import Cadical153
def colourable(n, E, k):
    s = Cadical153(); x = lambda v, c: v*k+c+1
    for v in range(n):
        s.add_clause([x(v, c) for c in range(k)])
        for c, d in itertools.combinations(range(k), 2): s.add_clause([-x(v, c), -x(v, d)])
    for e in E:
        for c in range(k): s.add_clause([-x(v, c) for v in e])
    r = s.solve(); s.delete(); return r
random.seed(1)
for n in range(5, 13):
    need3 = bad = 0
    for _ in range(1500):
        E = set()
        for e in range(n):
            o = [v for v in range(n) if v != e]
            if random.random() < .5:
                a = random.choice(o); E |= {frozenset((a, b, e)) for b in o if b != a}
            else:
                T = random.sample(o, 3); E |= {frozenset((*p, e)) for p in itertools.combinations(T, 2)}
        if not colourable(n, E, 2):
            need3 += 1; bad += not colourable(n, E, 3)
    print(n, "samples 1500, not 2-colourable:", need3, ", not 3-colourable:", bad)
