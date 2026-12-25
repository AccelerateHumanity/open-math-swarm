# Brute-force check of the reduction Multicolored Clique -> Max-ILP (k variables, d = n-1).
import itertools, random

def mcc(k, n, E):
    return any(all(((i, f[i]), (j, f[j])) in E for i, j in itertools.combinations(range(k), 2))
               for f in itertools.product(range(n), repeat=k))

def build(k, n, E):
    # constraints: (coeff dict, rhs, sense) meaning sum coeff*x  <= rhs  or >= rhs
    C = []
    m = 0
    for i, j in itertools.combinations(range(k), 2):
        for u in range(n):
            for v in range(n):
                if ((i, u), (j, v)) in E:
                    m += 1
                    s = n * u + v
                    C.append(({i: n, j: 1}, s, '<='))
                    C.append(({i: n, j: 1}, s, '>='))
    C.append(({}, 1, '>='))  # 0 >= 1, always violated
    budget = m - k * (k - 1) // 2 + 1
    return C, n - 1, budget

def maxilp(k, C, d, budget):
    if budget < 1:
        return False
    for x in itertools.product(range(d + 1), repeat=k):
        viol = 0
        for coef, rhs, sense in C:
            val = sum(c * x[v] for v, c in coef.items())
            ok = val <= rhs if sense == '<=' else val >= rhs
            viol += not ok
        if viol <= budget:
            return True
    return False

random.seed(1)
cnt = [0, 0]
for trial in range(3000):
    k = random.randint(2, 4); n = random.randint(2, 3)
    p = random.choice([0.3, 0.5, 0.7, 0.9])
    E = set()
    for i, j in itertools.combinations(range(k), 2):
        for u in range(n):
            for v in range(n):
                if random.random() < p:
                    E.add(((i, u), (j, v)))
    C, d, b = build(k, n, E)
    a = mcc(k, n, E); r = maxilp(k, C, d, b)
    assert a == r, (k, n, E)
    cnt[a] += 1
print("all agree; NO/YES counts:", cnt)
