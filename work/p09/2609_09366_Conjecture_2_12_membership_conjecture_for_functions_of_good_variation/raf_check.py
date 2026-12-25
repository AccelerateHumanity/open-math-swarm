# Numerical check of the counterexample g = 1 on (0,1), g(1) = d.
# Solves sum_{k<=n} a_k g(k/n) = n^{-beta} directly (O(n^2)) and prints n^beta A(n).
def g(x, d):
    return d if x == 1 else 1.0
def run(beta, d, N):
    a = [0.0]*(N+1)
    out = {}
    for n in range(1, N+1):
        s = sum(a[k]*g(k/n if k < n else 1, d) for k in range(1, n))
        a[n] = (n**(-beta) - s)/g(1, d)
        if n in (10, 100, 1000, N):
            out[n] = n**beta*sum(a[1:n+1])
    return out
for d in (2.0, 0.75, 5.0):
    for beta in (-3.0, -0.5, 0.0, 0.5, 1.0, 2.0, 7.0):
        print(d, beta, run(beta, d, 2000))
