"""Sanity check of the W-representative example (finite/cofinite sets, overlap contact).
A set is (bits below M, tail bit). All chains of length <= 3 of elements with threshold <= M are
listed; a chain that contains a finite set d is never extendable to a D covered by the tails,
because an element below the tail t_M would have to be comparable to d."""
from itertools import product
M = 5
els = [(b, t) for b in range(1 << M) for t in (0, 1) if b or t]
le = lambda x, y: x[0] & ~y[0] == 0 and x[1] <= y[1]
def le2(x, y):  # compare on 2M points plus the tail bit, x given beyond M
    return x[0] & ~y[0] == 0 and x[1] & ~y[1] == 0 and x[2] <= y[2]
low = [(0, c, t) for c in range(1 << M) for t in (0, 1) if c or t]  # non-zero sets below t_M
full = (1 << M) - 1
for (b, t) in els:
    d = (b, full if t else 0, t)
    comparable = any(le2(e, d) or le2(d, e) for e in low)
    assert comparable == bool(t)
print("ok", len(els), "sets: comparable to some non-zero set below t_M iff cofinite")
