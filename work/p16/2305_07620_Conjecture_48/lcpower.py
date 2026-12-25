# powers of f: which are log-concave (exact integers)
from verify import prod, mul
f = prod({4: 8, 9: 7, 30: 2}); g = [1]
for k in range(1, 26):
    g = mul(g, f)
    bad = [i for i in range(1, len(g)//2+1) if g[i]**2 < g[i-1]*g[i+1]]
    print(k, "log-concave" if not bad else ("fails at", bad[:8]), flush=True)
    if not bad: break
