"""(a) The paper's Theorem 1.9 set F = C u D overloads a row (load D+1) for every even D tested.
(b) Corrected construction: B=[0,n-1], r=floor(D/2), G=[D+1,D+r], A=[0,n+r-1]\\G,
F = [0,D-1] u G u (G+n-1) u [2n+r-1-D, 2n+r-2]. Claim: for n >= 2D+r+2, every row load <= D,
F subset A+B, and |A+B \\ F| = 2n-1-floor(5D/2)."""
bad_paper = []
for D in range(1, 31):
    r = D // 2
    for n in range(2 * D, 2 * D + 40):
        A = list(range(1, n - D + 1)) + list(range(n - D + r + 1, n + r + 1)); B = list(range(1, n + 1))
        C = {x + y for x in range(n - D + 1, n - D + r + 1) for y in (1, n)}
        F = C | set(range(2, D + 2)) | set(range(2 * n + r - D + 1, 2 * n + r + 1))
        if max(sum(1 for a in A if a + b in F) for b in B) > D: bad_paper.append((D, n))
print("paper construction overloaded for D in", sorted({d for d, _ in bad_paper}))
print("  odd D overloaded?", any(d % 2 for d, _ in bad_paper))
ok = True
for D in range(1, 41):
    r = D // 2
    for n in range(2 * D + r + 2, 2 * D + r + 60):
        G = set(range(D + 1, D + r + 1))
        A = [x for x in range(n + r) if x not in G]; B = list(range(n))
        S = {a + b for a in A for b in B}
        F = set(range(D)) | G | {g + n - 1 for g in G} | set(range(2 * n + r - 1 - D, 2 * n + r - 1))
        cond = (len(A) == n and F <= S and max(sum(1 for a in A if a + b in F) for b in B) <= D
                and len(S - F) == 2 * n - 1 - (5 * D) // 2)
        if not cond: ok = False; print("FAIL", D, n)
print("corrected construction verified for D<=40, 2D+r+2 <= n < 2D+r+60:", ok)
