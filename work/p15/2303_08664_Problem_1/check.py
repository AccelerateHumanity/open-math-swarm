"""Sanity check of the key step for finite/cofinite sets with overlap contact: a non-zero set d is
comparable with some non-zero set contained in the tail t_M iff d is cofinite. Tested for all d that
are constant from M = 5 on; the sets below t_M tested are those constant from 2M on."""
M = 5
els = [(b, t) for b in range(1 << M) for t in (0, 1) if b or t]
def le2(x, y):  # compare on 2M points plus the tail bit, x given beyond M
    return x[0] & ~y[0] == 0 and x[1] & ~y[1] == 0 and x[2] <= y[2]
low = [(0, c, t) for c in range(1 << M) for t in (0, 1) if c or t]  # non-zero sets below t_M
full = (1 << M) - 1
for (b, t) in els:
    d = (b, full if t else 0, t)
    comparable = any(le2(e, d) or le2(d, e) for e in low)
    assert comparable == bool(t)
print("ok", len(els), "sets: comparable to some non-zero set below t_M iff cofinite")
