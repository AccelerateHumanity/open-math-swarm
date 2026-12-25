"""Independent exact check of published counterexamples to arXiv:2503.16403, Conj. 7.1.
Poset: chains A_1<..<A_m, B_1<..<B_n, plus relations ('A',i,j): A_i<B_j or ('B',j,i): B_j<A_i.
Method 1: c1 = sum_k (-1)^(k-1) e_k/k, e_k = strict chains of ideals of length k.
Method 2: count maps to {1..t} for t=0..m+n and interpolate; gives every coefficient."""
from fractions import Fraction as F
def ideals(m, n, rel):
    S = []
    for a in range(m+1):
        for b in range(n+1):
            if all((b < y or a >= x) if k == 'A' else (a < y or b >= x) for k, x, y in rel):
                S.append((a, b))
    return S
def c1_chains(m, n, rel):
    S = set(ideals(m, n, rel)); N = m+n
    v = {(0, 0): 1}; tot = F(0)
    for k in range(1, N+1):
        P = {}  # P[a,b] = sum of v over (a',b') <= (a,b)
        for a in range(m+1):
            r = 0
            for b in range(n+1):
                r += v.get((a, b), 0); P[a, b] = r + P.get((a-1, b), 0)
        v = {s: P[s]-v.get(s, 0) for s in S}
        tot += F((-1)**(k-1)*v[m, n], k)
    return tot
def poly(m, n, rel):
    S = set(ideals(m, n, rel)); N = m+n
    v = {(0, 0): 1}; vals = [0]
    for t in range(1, N+1):
        P = {}
        for a in range(m+1):
            r = 0
            for b in range(n+1):
                r += v.get((a, b), 0); P[a, b] = r + P.get((a-1, b), 0)
        v = {s: P[s] for s in S}; vals.append(v[m, n])
    d = vals[:]; res = [F(0)]*(N+1); basis = [F(1)]  # Newton basis C(t,i)
    for i in range(N+1):
        for j, c in enumerate(basis): res[j] += d[0]*c
        d = [d[j+1]-d[j] for j in range(len(d)-1)]
        nb = [F(0)]*(len(basis)+1)
        for j, c in enumerate(basis): nb[j+1] += c/(i+1); nb[j] -= c*i/(i+1)
        basis = nb
    return res
def brute(m, n, rel, t):
    from itertools import combinations_with_replacement as C
    return sum(all((x[i-1] <= y[j-1]) if k == 'A' else (y[i-1] <= x[j-1]) for k, i, j in rel)
               for x in C(range(t), m) for y in C(range(t), n))
if __name__ == '__main__':
    for m, n, rel in [(3, 3, [('A',1,2),('A',2,3)]), (3, 2, [('A',1,2),('B',1,3)])]:
        p = poly(m, n, rel)
        assert all(sum(c*t**i for i, c in enumerate(p)) == brute(m, n, rel, t) for t in range(1, 6))
    for name, m, n, rel in [('Li-Rahmani 22+21', 22, 21, [('A',1,17),('A',13,18)]),
                            ('Correia 21+22', 21, 22, [('B',1,16),('B',15,17)])]:
        a = c1_chains(m, n, rel); p = poly(m, n, rel)
        assert a == p[1] and sum(p) == 1 and p[0] == 0
        print(name, 'ideals', len(ideals(m, n, rel)), 'c1 =', a, 'negative degrees', [i for i, c in enumerate(p) if c < 0])
