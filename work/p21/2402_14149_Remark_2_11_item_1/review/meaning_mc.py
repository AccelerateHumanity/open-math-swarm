"""Simulate the process exactly as in the Lean definitions (rates, jumpLaw, law, jumpTime, TMRCA)
from Sum.inl (l,0) and compare the mean of TMRCA with A + f(l), where f solves (2.15) of the paper
and (1+2c)A = 1 + 2c*mean, i.e. A = 1 + 2 int f dmu. mu = sum c_i delta_{l_i}, also mu = 0."""
import random
random.seed(1)
def exact(ls, cs, test):
    f = {x: 0.0 for x in set(ls) | set(test)}
    for _ in range(20000):
        f = {x: 1/x + sum(c*f[m]/(x+m) for m, c in zip(ls, cs))/(1+sum(c/(x+m) for m, c in zip(ls, cs))) for x in f}
    A = 1 + 2*sum(c*f[m] for m, c in zip(ls, cs))
    return [A + f[x] for x in test]
def sample(ls, cs, l):
    c = sum(cs); s = ((l, 0)); t = 0.0
    while True:
        if s == "merged": return t          # state Sum.inr 0
        a, b = s
        ra = c if a == 0 else a; rb = c if b == 0 else b; m = 1 if a == b == 0 else 0
        r = ra+rb+m; t += random.expovariate(1)/r
        u = random.random()*r
        if u < ra: s = (random.choices(ls, cs)[0] if a == 0 else 0, b)
        elif u < ra+rb: s = (a, random.choices(ls, cs)[0] if b == 0 else 0)
        else: s = "merged"
N = 200000
for ls, cs in [([], []), ([1.0], [1.0]), ([0.5, 3.0], [0.7, 1.2]), ([0.3, 1.0, 20.0], [0.1, 0.5, 4.0])]:
    test = [0.4, 1.0, 5.0]; ex = exact(ls, cs, test)
    for l, e in zip(test, ex):
        x = [sample(ls, cs, l) for _ in range(N)]; m = sum(x)/N
        sd = (sum((y-m)**2 for y in x)/N/N)**.5
        print(ls, cs, "l=", l, "exact %.4f  MC %.4f +- %.4f" % (e, m, sd))
