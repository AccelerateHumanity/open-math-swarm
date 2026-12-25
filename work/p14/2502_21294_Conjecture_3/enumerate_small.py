"""Exhaustive check of Conjecture 3 (arXiv:2502.21294) for small n, over F_2.
Reads all graphs on n vertices up to isomorphism from nauty's geng.
Usage: python3 enum.py n
Prints, for each m, the maximum of b1, the number of maximisers, the number of them without a
complete bipartite spanning subgraph (connected complement)."""
import subprocess, sys, shutil
from collections import defaultdict
n = int(sys.argv[1])
geng = shutil.which("geng") or shutil.which("nauty-geng")
def dec(line):
    bits = "".join(format(ord(c) - 63, "06b") for c in line[1:])
    adj = [0] * n; t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t] == "1": adj[i] |= 1 << j; adj[j] |= 1 << i
            t += 1
    return adj
def comps(adj):
    seen = 0; c = 0
    for v in range(n):
        if not seen >> v & 1:
            c += 1; st = [v]; seen |= 1 << v
            while st:
                u = st.pop(); new = adj[u] & ~seen; seen |= new
                while new:
                    w = new & -new; st.append(w.bit_length() - 1); new ^= w
    return c
def b1(adj):
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1]
    idx = {x: t for t, x in enumerate(E)}
    piv = {}; r = 0
    for i, j in E:
        common = adj[i] & adj[j] & ~((1 << (j + 1)) - 1)
        while common:
            w = common & -common; common ^= w; k = w.bit_length() - 1
            v = 1 << idx[i, j] | 1 << idx[i, k] | 1 << idx[j, k]
            while v:
                h = v.bit_length()
                if h in piv: v ^= piv[h]
                else: piv[h] = v; r += 1; break
    return len(E) - (n - comps(adj)) - r, len(E)
best = defaultdict(lambda: [-1, 0, 0, None])
full = (1 << n) - 1
for line in subprocess.Popen([geng, "-q", str(n)], stdout=subprocess.PIPE, text=True).stdout:
    adj = dec(line.strip()); b, m = b1(adj)
    x = best[m]
    if b > x[0]: x[:] = [b, 0, 0, None]
    if b == x[0]:
        x[1] += 1
        if comps([full & ~adj[v] & ~(1 << v) for v in range(n)]) == 1:
            x[2] += 1; x[3] = line.strip()
for m in sorted(best):
    b, c, bad, w = best[m]
    if b > 0 and m >= n * n // 4:
        print(f"n={n} m={m} max={b} maximisers={c} without_split={bad}", ("e.g. " + w) if bad else "")
b0 = [m for m in best if best[m][0] == 0 and m >= n * n // 4]
print("max is 0 for m in", sorted(b0))
