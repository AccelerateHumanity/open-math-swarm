"""Checks for S = {132,213,231,312,321} (all patterns of length 3 except 123).
Part 1: brute force over all rooted forests, directly from the definition of containment.
Part 2: the formulas t_n = 0!+...+(n-1)!, f = exp(t), and the ratio f_n/t_{n+1}."""
from itertools import product, combinations
from math import factorial, comb, exp
S = {(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)}
def brute(n, S):
    f = t = 0
    for p in product(range(n+1), repeat=n):          # p[v-1] = parent of v, 0 = root
        ok = True; roots = 0
        for v in range(1, n+1):
            chain = [v]; u = p[v-1]
            while u and len(chain) <= n: chain.append(u); u = p[u-1]
            if u: ok = False; break                  # cycle
            roots += len(chain) == 1
            chain.reverse()                          # root ... v
            for c in combinations(chain, 3):
                r = tuple(sorted(c).index(x)+1 for x in c)
                if r in S: ok = False; break
            if not ok: break
        if ok: f += 1; t += roots == 1
    return f, t
N = 400
t = [0]+[sum(factorial(j) for j in range(n)) for n in range(1, N+2)]
f = [1]
for m in range(N): f.append(sum(comb(m,k)*t[k+1]*f[m-k] for k in range(m+1)))
for n in range(1, 8):
    b = brute(n, S); print(n, b, (f[n], t[n])); assert b == (f[n], t[n])
for n in (5,10,20,50,100,200,400): print(n, "f_n/t_{n+1} =", f[n]*10**12//t[n+1]/10**12, " f_n/n! =", f[n]*10**12//factorial(n)/10**12)
print("exp(int_0^1 (e^u-1)/u du) =", exp(sum(1/(k*factorial(k)) for k in range(1,30))))
