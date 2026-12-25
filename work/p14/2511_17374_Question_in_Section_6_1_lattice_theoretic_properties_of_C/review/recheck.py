"""Independent finite recheck of the facts used in the non-distributivity proof.

State of a P-type theory: index i (P_i true) or None. A theory F is a function
state -> set of allowed cardinalities, cardinalities from {1..2N+2, INF}.
Truncated to N predicates; all subsets A of {0..N-1} are tried.
S ranges over random theories with one unary predicate U and one nullary V: a set of
model types (v, a, b): V has value v, a elements in U, b elements outside U (a or b may be INF).
Formulas: random Boolean combinations of x=y, U(x), V, Q_j (three variables).
"""
import itertools, random, sys
N = 3; INF = 10**6; K = 3
CARD = list(range(1, 2*N+3)) + [INF]
subsets = [frozenset(i for i in range(N) if m >> i & 1) for m in range(2**N)]
full = frozenset(range(N))
T = lambda B: (lambda i, n: i is None or n == 2*i+2 or (n == 2*i+1 and i in B))
R = lambda B: (lambda i, n: i is None or n == INF or (n == 2*i+1 and i in B))
E = lambda i, n: i is None or n == 2*i+1
states = [None] + list(range(N))

# (0)/(1): allowed cardinalities for two P-type theories, per pair of states
def allowed(F, G, i, j): return [n for n in CARD if F(i, n) and G(j, n)]
def top(F, G): return {(i, j): max(allowed(F, G, i, j), default=0) for i in states for j in states}
def same(tabs): assert all(t == tabs[0] for t in tabs)
single = lambda F: {i: max(n for n in CARD if F(i, n)) for i in states}
same([single(T(B)) for B in subsets]); same([single(R(B)) for B in subsets])
same([top(T(B), R(full - B)) for B in subsets])          # table does not depend on B
same([top(T(full - B), R(B)) for B in subsets])
print("T+E", top(T(full), E)); print("T+R_empty", top(T(full), R(frozenset())))
print("T_A+R_{A^c}", top(T(subsets[1]), R(full - subsets[1])))
for A in subsets:
    assert {i for i in range(N) if allowed(T(full), R(A), i, i)} == set(A)
# (2): models of T = models of T_A union models of T_{A^c}
for A in subsets:
    for i in states:
        for n in CARD:
            assert T(full)(i, n) == (T(A)(i, n) or T(full - A)(i, n))
print("tables, (1), (2) ok")

# (2'),(3) on formulas
def rand_formula(d):
    if d == 0 or random.random() < .15:
        r = random.random()
        if r < .3: return ('eq', random.randrange(K), random.randrange(K))
        if r < .55: return ('U', random.randrange(K))
        if r < .65: return ('V',)
        return ('Q', random.randrange(N))
    op = random.choice(['and', 'or', 'not', 'imp'])
    return (op, rand_formula(d-1)) if op == 'not' else (op, rand_formula(d-1), rand_formula(d-1))
def ev(f, part, col, v, q):
    o = f[0]
    if o == 'eq': return part[f[1]] == part[f[2]]
    if o == 'U': return col[part[f[1]]]
    if o == 'V': return v
    if o == 'Q': return q == f[1]
    if o == 'not': return not ev(f[1], part, col, v, q)
    a = ev(f[1], part, col, v, q); b = ev(f[2], part, col, v, q)
    return (a and b) if o == 'and' else (a or b) if o == 'or' else (not a or b)
def occ(f):
    if f[0] == 'Q': return {f[1]}
    return set().union(*[occ(g) for g in f[1:] if isinstance(g, tuple)], set())
parts = [p for p in itertools.product(range(K), repeat=K)
         if all(p[i] <= max(p[:i], default=-1) + 1 for i in range(K))]
arr = [(p, c) for p in parts for c in itertools.product([False, True], repeat=max(p)+1)]
types = [(v, a, b) for v in (False, True) for a in list(range(0, 2*N+3)) + [INF]
         for b in list(range(0, 2*N+3)) + [INF] if 1 <= a+b <= 2*N+2 or a+b >= INF]
def sat(S, F, f, qs=states):
    for q in qs:
        for v, a, b in S:
            n = min(a+b, INF)
            if not F(q, n): continue
            for p, c in arr:
                if sum(c) <= a and len(c) - sum(c) <= b and ev(f, p, c, v, q): return True
    return False
def main(trials, seed):
    random.seed(seed); st = [0, 0, 0, 0]
    for _ in range(trials):
        S = random.sample(types, random.choice([1, 2, 3, 5, 8, 15]))
        f = rand_formula(random.choice([2, 3, 4, 5])); A = random.choice(subsets); Ac = full - A
        assert sat(S, T(full), f) == (sat(S, T(A), f) or sat(S, T(Ac), f))
        lhs = sat(S, R(A), f); a = sat(S, R(frozenset()), f)
        def b(js): return any(sat(S, E, ('and', f, ('Q', j))) and not sat(S, R(Ac), ('and', f, ('Q', j))) for j in js)
        b1, b2 = b(sorted(occ(f))), b(range(N))
        assert lhs == (a or b1) == (a or b2), (S, f, A)
        st[0] += lhs; st[1] += a; st[2] += (not a) and b1; st[3] += not lhs
    print("trials", trials, "sat in S+R_A", st[0], "via (a)", st[1], "only via (b)", st[2], "unsat", st[3])
main(int(sys.argv[1]), 1)
