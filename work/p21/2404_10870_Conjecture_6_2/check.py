"""Numerical sanity check of the counterexample (the proof does not depend on it).
Words in F(a,b): tuples over {1,-1,2,-2}; group elements of G = F(a,b) x F(c,d): pairs."""
import random
def mul(u, v):
    u = list(u)
    for x in v:
        if u and u[-1] == -x: u.pop()
        else: u.append(x)
    return tuple(u)
inv = lambda u: tuple(-x for x in reversed(u))
base = [((1,), ()), ((1, 1), (1,)), ((2,), ()), ((1, 2), (2,))]
S = [g for u, v in base for g in ((u, v), (inv(u), inv(v)))]
gm = lambda x, s: (mul(x[0], s[0]), mul(x[1], s[1]))
def bd(X, m, T): return sum(m(x, s) not in X for x in X for s in T)
SQ = [s[0] for s in S]
assert len(set(S)) == len(set(SQ)) == 8 and () not in SQ
def low(m, T, e, trials, size):
    """smallest value of |boundary| - 4|X| over grown random and greedy sets"""
    best = 10**9
    for t in range(trials):
        X = {e}
        while len(X) < size:
            cand = [m(x, s) for x in random.sample(sorted(X), min(4, len(X))) for s in T]
            cand = [y for y in cand if y not in X]
            if not cand: continue
            y = min(cand, key=lambda y: -sum(m(y, s) in X for s in T)) if t % 2 else random.choice(cand)
            X.add(y)
            best = min(best, bd(X, m, T) - 4 * len(X))
    return best
random.seed(1)
print("min boundary - 4|X|: quotient", low(mul, SQ, (), 60, 40), " G", low(gm, S, ((), ()), 60, 40))
for n in (5, 10, 20, 40):
    X = {((1,) * i, (1,) * j) for i in range(n) for j in range(n)}
    Y = {(1,) * i for i in range(n)}
    print(n, "G box", bd(X, gm, S) / (8 * len(X)), " quotient segment", bd(Y, mul, SQ) / (8 * n))
