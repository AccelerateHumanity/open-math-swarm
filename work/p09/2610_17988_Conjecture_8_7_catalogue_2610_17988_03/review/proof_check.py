# Independent exact recheck (integers and Fractions only) of the steps of the proof on random examples.
# phi_P is determined at ALL degrees: h has degree <= n, H=(1-t^2)^p L has degree < 2p.
import itertools, random, sys
from fractions import Fraction as F
from math import gcd
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
N = 60                                   # truncation for series
def mul(a, b):
    r = [0]*N
    for i, x in enumerate(a[:N]):
        if x:
            for j, y in enumerate(b[:N-i]): r[i+j] += x*y
    return r
def pw(a, e):
    r = [1]+[0]*(N-1)
    for _ in range(e): r = mul(r, a)
    return r
def inv(base, e):                        # 1/base^e, base[0]=1
    d = pw(base, e); r = [0]*N
    for i in range(N): r[i] = (i == 0) - sum(d[j]*r[i-j] for j in range(1, i+1))
    return r
def det(M):
    M = [list(map(F, r)) for r in M]; n = len(M); D = F(1)
    for i in range(n):
        k = next((k for k in range(i, n) if M[k][i]), None)
        if k is None: return 0
        if k != i: M[i], M[k] = M[k], M[i]; D = -D
        D *= M[i][i]
        for k in range(i+1, n):
            c = M[k][i]/M[i][i]
            for j in range(i, n): M[k][j] -= c*M[i][j]
    return int(D)
def coords(B, x):                        # coordinates of x in independent rows B, None if dependent / not in span
    m = len(B); M = [[F(B[j][i]) for j in range(m)]+[F(x[i])] for i in range(len(x))]; r = 0
    for c in range(m):
        k = next((k for k in range(r, len(M)) if M[k][c]), None)
        if k is None: return None
        M[r], M[k] = M[k], M[r]; M[r] = [a/M[r][c] for a in M[r]]
        for k in range(len(M)):
            if k != r and M[k][c]: M[k] = [a-M[k][c]*b for a, b in zip(M[k], M[r])]
        r += 1
    return None if any(row[-1] for row in M[r:]) else [M[i][-1] for i in range(m)]
def facets(V):                           # V: homogeneous points; linear facet functionals of cone(V)
    d = len(V[0]); out = set()
    for T in itertools.combinations(V, d-1):
        nu = [(-1)**i*det([[r[j] for j in range(d) if j != i] for r in T]) for i in range(d)]
        g = 0
        for a in nu: g = gcd(g, a)
        if not g: continue
        s = [sum(a*b for a, b in zip(nu, v)) for v in V]
        if min(s) >= 0: out.add(tuple(a//g for a in nu))
        elif max(s) <= 0: out.add(tuple(-a//g for a in nu))
    return out
def pts(V, fac, k):
    d = len(V[0])-1; rng = [range(k*min(v[i] for v in V), k*max(v[i] for v in V)+1) for i in range(d)]
    for x in itertools.product(*rng):
        x += (k,)
        if all(sum(a*b for a, b in zip(f, x)) >= 0 for f in fac): yield x
def types(d):
    for c in range(d//2+1):
        for b in range(d-2*c+1):
            S = [[0]*d for _ in range(d)]
            for i in range(d-2*c): S[i][i] = -1 if i < b else 1
            for j in range(c): i = d-2*c+2*j; S[i][i+1] = S[i+1][i] = 1
            yield S, b, c
geo = lambda m: [1]*m
tot = eff = bad = dec = 0; pq = set()
for d, reps in ((1, 6), (2, 25), (3, 14), (4, 3)):
  for S, b, c in types(d):
    for _ in range(reps):
        while True:                      # affine shift v with Sv+v=0
            v = [random.randint(-1, 1) for _ in range(d)]
            if all(sum(S[i][j]*v[j] for j in range(d)) == -v[i] for i in range(d)): break
        if b == c == 0: continue
        act = lambda x: tuple(sum(S[i][j]*x[j] for j in range(d))+x[d]*v[i] for i in range(d))+(x[d],)
        V = set()
        for _ in range(random.randint(2, 4)):
            x = tuple(random.randint(-1, 1 if d > 2 else 3) for _ in range(d))+(1,)
            V |= {x, act(x)}
        V = sorted(V); fac = facets(V) if len(V) > d else []
        if len(V) <= d or not any(det(T) for T in itertools.combinations(V, d+1)): continue
        q = b+c; p = d+1-q
        A = [0]*N; L = [0]*N; fixed = {}
        for k in range(max(d, 2*p-1)+1):
            P = list(pts(V, fac, k)); fixed[k] = [x for x in P if act(x) == x]
            A[k] = len(P); L[k] = len(fixed[k])
        h = mul(pw([1, -1], d+1), A)[:d+1]+[0]*(N-d-1)
        H = mul(pw([1, 0, -1], p), L)[:2*p]+[0]*(N-2*p)
        assert min(H) >= 0 and min(h) >= 0
        A = mul(h, inv([1, -1]+[0]*N, d+1)); L = mul(H, inv([1, 0, -1]+[0]*N, p))
        f = mul(mul(pw([1, -1], p), pw([1, 1], q)), L)
        assert all((x-y) % 2 == 0 for x, y in zip(h, f))
        # half-open decomposition of the fixed cone with an integer generic cost and direction
        U = sorted({tuple(a+b for a, b in zip(x, act(x))) for x in V})
        for _try in range(20):
            cost = [random.randint(0, 10**6) for _ in U]; la = [random.randint(1, 10**6) for _ in U]
            w = [sum(l*u[i] for l, u in zip(la, U)) for i in range(d+1)]; good = []; ok = True
            for s in itertools.combinations(range(len(U)), p):
                B = [U[i] for i in s]; cw = coords(B, w)
                if cw is None: continue
                if 0 in cw: ok = False
                red = [sum(a*cost[i] for a, i in zip(coords(B, U[j]), s))-cost[j] for j in range(len(U)) if j not in s]
                if 0 in red: ok = False
                if all(r < 0 for r in red): good.append((B, cw))
            if ok: break
        assert ok
        ho = lambda x, cw: all(a > 0 or (a == 0 and e > 0) for a, e in zip(x, cw)); cell = [0]*(2*p)
        for k in range(2*p):
            for x in fixed[k]:
                C = [(cx, cw) for B, cw in good for cx in [coords(B, x)] if ho(cx, cw)]
                assert len(C) == 1       # covered exactly once
                cx, cw = C[0]
                cell[k] += all(not (a-1 > 0 or (a == 1 and e > 0)) for a, e in zip(cx, cw))
        assert cell == H[:2*p]; dec += 1 # fundamental cells give H
        E = all(abs(y) <= x for x, y in zip(h, f)); tot += 1; eff += E; pq.add((p, q))
        for m in range(2, 8):
            K = (N-1)//m+1; pad = lambda s: s+[0]*(N-len(s))
            hm = mul(pw([1, -1], d+1), pad(A[::m]))[:K]
            fm = mul(mul(pw([1, -1], p), pw([1, 1], q)), pad(L[::m]))[:K]
            Sp = mul(pw(geo(m), d+1), h); assert hm == Sp[::m][:K]
            if m % 2:
                X = mul(mul(pw(geo(m), p), pw([(-1)**i for i in range(m)], q)), f)
            else:
                S2 = [1-i % 2 for i in range(m)]; HS = mul(pw(S2, p), H)
                X = mul(HS, pw([1]+[0]*(m-1)+[1], q)); Y = mul(HS, pw(mul(geo(m), [1, 1]), q))
                assert Y == mul(pw(geo(m), d+1), f) and all(abs(a) <= z for a, z in zip(X, Y))
            assert fm == X[::m][:K]
            r = all(abs(y) <= x for x, y in zip(hm, fm))
            if E: assert all(abs(a) <= z for a, z in zip(X, Sp)) and r, (V, S, v, m)
            elif not r: bad += 1
            if m % 2 == 0: assert r
print('polytopes', tot, 'effective', eff, 'decompositions checked', dec, '(p,q):', sorted(pq))
print('non-effective dilates of non-effective P seen:', bad, '; all assertions passed')
