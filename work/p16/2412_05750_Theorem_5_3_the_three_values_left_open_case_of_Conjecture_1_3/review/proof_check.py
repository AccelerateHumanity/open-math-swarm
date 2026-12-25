"""Independent recheck: decode the base-6 codes in solution.lean and rebuild every path;
also check certificates.txt. Shares no code with verify.py."""
import re, os
from collections import Counter
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = open(D + '/solution.lean').read()
total = 0
for v in (47, 49, 59):
    body = re.search(r'def table%d : List \(List ℕ\) := \[(.*?)\]\s*\]' % v, src, re.S).group(1) + ']'
    rows = [[int(t) for t in re.findall(r'\d+', r)] for r in re.findall(r'\[([^\[\]]*)\]', body)]
    assert len(rows) == v - 3, (v, len(rows))
    seen = set(); leftover = 0
    for b, row in enumerate(rows, 1):
        assert len(row) == v - 2 - b
        for c, code in enumerate(row, 1):
            p = [0]
            for _ in range(v - 1):
                code, d = divmod(code, 6)
                p.append((p[-1] + (1, 6, 18, -1, -6, -18)[d]) % v)
            leftover += code != 0
            assert sorted(p) == list(range(v))
            L = Counter(min(abs(x - y), v - abs(x - y)) for x, y in zip(p, p[1:]))
            assert L == Counter({1: v - 1 - b - c, 6: b, 18: c}), (v, b, c, L)
            seen.add((b, c))
    want = {(b, c) for b in range(1, v) for c in range(1, v) if b + c < v - 1}
    assert seen == want
    total += len(seen)
    print(v, 'Lean table ok:', len(seen), 'paths; codes with unused leading digits:', leftover)
print('Lean tables total', total)
got = set(); n = 0
for line in open(D + '/certificates.txt'):
    v, a, b, c, *p = map(int, line.split()); n += 1
    assert v in (47, 49, 59) and min(a, b, c) > 0 and a + b + c == v - 1 and sorted(p) == list(range(v))
    # circular distance computed by residues rather than by the min formula
    s = Counter((y - x) % v for x, y in zip(p, p[1:]))
    assert (s[1] + s[v-1], s[6] + s[v-6], s[18] + s[v-18]) == (a, b, c)
    got.add((v, a, b, c))
assert len(got) == n == sum((v-2)*(v-3)//2 for v in (47, 49, 59))
print('certificates.txt ok:', n)
