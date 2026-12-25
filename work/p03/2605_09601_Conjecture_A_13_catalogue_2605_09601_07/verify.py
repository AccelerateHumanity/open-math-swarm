"""Exact finite test of Conjecture A.13 of arXiv:2605.09601 straight from the definitions.
Camb = image of the weak order under eta (Def. A.2 / A.12); u(x) from D(x,y,u)=0 (Prop. 5.13).
Also tests Lemma A.4 and the orientation O(T) of the write-up."""
import itertools, sys
from collections import deque
def run(typ, n):
    # labels 0..M ; type B: label -(n+1)..-1,1..n+1 -> 0..2n+1, negation = M - i
    m = n+1 if typ == 'A' else 2*n
    M = m+1
    res = set()
    if typ == 'A':
        perms = list(itertools.permutations(range(1, m+1)))
        sides = list(itertools.product([0, 1], repeat=m))
    else:
        perms = []
        for p in itertools.permutations(range(1, n+1)):
            for s in itertools.product([0, 1], repeat=n):
                h = [x if e == 0 else M-x for x, e in zip(p, s)]
                perms.append(tuple(h+[M-x for x in reversed(h)]))
        sides = [s+tuple(1-x for x in reversed(s)) for s in itertools.product([0, 1], repeat=n)]
    ps = set(perms)
    for sd in sides:
        up = lambda j: sd[j-1] == 1
        key = {0: 0, M: M}
        for j in range(1, m+1): key[j] = j if up(j) else 2*M-j      # clockwise order
        order = sorted(key, key=key.get); nxt = {order[i]: order[(i+1) % len(order)] for i in range(len(order))}
        def eta(s):
            C = {0, M} | {j for j in range(1, m+1) if not up(j)}; E = set()
            for i in range(m+1):
                L = sorted(C); E |= {frozenset(e) for e in zip(L, L[1:])}
                if i < m: C ^= {s[i]}
            return frozenset(E)
        et = {s: eta(s) for s in perms}
        V = sorted(set(et.values()), key=lambda t: sorted(map(sorted, t)))
        idx = {t: i for i, t in enumerate(V)}
        R = set()
        for s in perms:
            for i in range(m-1):
                if s[i] < s[i+1]:
                    q = list(s); q[i], q[i+1] = q[i+1], q[i]
                    if typ == 'B' and i != n-1:
                        j = m-2-i; q[j], q[j+1] = q[j+1], q[j]
                    q = tuple(q); assert q in ps
                    if et[s] != et[q]: R.add((idx[et[s]], idx[et[q]]))
        N = len(V); up_ = [[] for _ in V]
        for a, b in R: up_[a].append(b)
        reach = []
        for a in range(N):
            seen = {a}; st = [a]
            while st:
                for y in up_[st.pop()]:
                    if y not in seen: seen.add(y); st.append(y)
            reach.append(seen)
        for a, b in R: assert a not in reach[b]
        cov = {(a, b) for a, b in R if not any(c not in (a, b) and b in reach[c] for c in reach[a])}
        assert cov == R
        def orient(T, t, t2):                     # True if t < t2 in O(T)
            d1 = [e for e in t-t2]; d2 = [e for e in t2-t]
            a, c = sorted(key[x] for x in d1[0])
            for e in d2:
                b, d = sorted(key[x] for x in e)
                if a < b < c < d or b < a < d < c: break
            else: assert 0
            Q = sorted([a, b, c, d]); flipd = Q[0] != a
            a, b, c, d = Q
            w = [sorted(key[x] for x in e) for e in T]
            W1 = any(a <= p < b and c <= q < d for p, q in w)
            W2 = any((b <= p < c and d <= q) or (p < a and b <= q < c) for p, q in w)
            assert W1 != W2
            return W1 != flipd
        T0 = et[tuple(range(1, m+1))]
        for a, b in R: assert orient(T0, V[a], V[b])      # Lemma A.4 / O(T0)=Camb
        dn = [[] for _ in V]
        for a, b in R: dn[b].append(a)
        def dist(x):
            d = {x: 0}; q = deque([x])
            while q:
                a = q.popleft()
                for b in up_[a]:
                    if d.get(b, 9**9) > d[a]: d[b] = d[a]; q.appendleft(b)
                for b in dn[a]:
                    if d.get(b, 9**9) > d[a]+1: d[b] = d[a]+1; q.append(b)
            return d
        d = [dist(x) for x in range(N)]
        for x in range(N):
            us = [u for u in range(N) if all(d[x][y]+d[y][u] == d[x][u] for y in range(N))]
            rot = frozenset(frozenset(nxt[p] for p in e) for e in V[x])
            assert us == [idx[rot]], (sd, x)
            for a, b in R:                          # order with least element x is O(x)
                assert orient(V[x], V[a], V[b]) == (d[x][a] == d[x][b])
        res.add(N)
    print(typ, n, 'orientations', len(sides), 'triangulations', res, 'ok', flush=True)
for a in sys.argv[1:]: run(a[0], int(a[1:]))
