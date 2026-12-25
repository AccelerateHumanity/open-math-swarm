# Independent check of the counterexample to Conjecture 1.10 (arXiv:2503.09121) with Delta = 3.
A = [x for x in range(31) if x not in (1, 2, 16, 17, 29)]
B = list(range(26))
F = {0, 1, 2, 3, 4, 16, 17, 41, 42, 52, 53, 54, 55}
Delta = 3
R = {(a, b) for a in A for b in B if a + b in F}          # forbidden pairs
deg = {b: sum(1 for a in A if (a, b) in R) for b in B}    # degree of R on B
restricted = {a + b for a in A for b in B if (a, b) not in R}
print("|A| =", len(A), " |B| =", len(B), " |B|<=|A|:", len(B) <= len(A))
print("max degree on B =", max(deg.values()), " degrees:", [deg[b] for b in B])
print("|A+B| =", len({a + b for a in A for b in B}))
print("|A +_R B| =", len(restricted))
bound = len(A) + len(B) - 1 - (5 * Delta) // 2
print("conjectured lower bound =", bound)
assert max(deg.values()) <= Delta and len(B) <= len(A) and len(restricted) < bound
print("COUNTEREXAMPLE CONFIRMED")
