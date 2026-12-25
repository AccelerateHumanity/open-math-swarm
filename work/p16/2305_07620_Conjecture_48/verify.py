# Independent check, plain integer arithmetic only (no computer algebra).
def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def divexact(a, b):
    a = a[:]; q = [0]*(len(a)-len(b)+1)
    for i in range(len(q)-1, -1, -1):
        q[i] = a[i+len(b)-1]
        for j, y in enumerate(b): a[i+j] -= q[i]*y
    assert not any(a); return q
def phi(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0: p = divexact(p, phi(d))
    return p
def prod(exps):
    f = [1]
    for n, e in exps.items():
        for _ in range(e): f = mul(f, phi(n))
    return f
if __name__ == "__main__":
    f = prod({4: 8, 9: 7, 30: 2})
    m = (len(f)-1)//2
    print("degree", len(f)-1, "sum", sum(f)); print(f[:m+1])
    assert f == f[::-1] and f[0] == 1 and min(f) > 0
    print("unimodal", all(f[i] <= f[i+1] for i in range(m)))
    print("log-concave", all(f[i]**2 >= f[i-1]*f[i+1] for i in range(1, len(f)-1)))
