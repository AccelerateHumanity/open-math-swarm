# Roots of f_n(λ) = F_{n+1} for the path graph: resolution of Conjecture 1.1 of arXiv:2510.02008

**Source.** R. Davis, N. Farnsworth, *A Note on Conjectures of Gullerud, Johnson, and Mbirika*, arXiv:2510.02008v1, Conjecture 1.1 and the bound conjectured in Section 2; originally Conjectures 5.4 and 5.5 of E. Gullerud, R. Johnson, aBa Mbirika, arXiv:2201.08490v3.

**Setting.** f_n(λ) = det(A(P_n) − λI), F_0 = 0, F_1 = 1, R_n = {λ ∈ ℂ : f_n(λ) = F_{n+1}}, n ≥ 1.

| Part | Claim | Result | Earlier work |
|---|---|---|---|
| (1) | R_n lies on an ellipse for each n | **false** (n = 8) | already refuted, by the same n = 8, in the repository kolinhuang0427/open-math-results (target `gullerud-2201.08490-conj5.4`, dated November 2026, with a Lean proof) |
| (2) | max Re over R_n is unbounded | **false** for all n | n ≡ 0 mod 4: Davis–Farnsworth; all n: M. O. Oyengo, arXiv:2611.21142, Cor. 4.5 (abs(Re) ≤ 3) |
| (3) | abs(Im) ≤ 1 | **true for all n** | n ≡ 0 mod 4: Davis–Farnsworth; all n with the weaker bound 5/4: Oyengo |
| (4) | n even: exactly two real roots | **true** | only for constants of absolute value ≥ Pell number P_{n+1} |
| (5) | n odd: exactly one real root, negative | **true** | same |
| Sect. 2 | abs(Re) ≤ √5 | **true for all n** | n ≡ 0 mod 4: Davis–Farnsworth |
| Conj. 5.5 | the n roots are distinct | **true** | none found |

The new results here are (3), (4), (5), the √5 bound and distinctness for all n. The closing section of arXiv:2611.21142 says that its Corollary 4.5 settles abs(Im) ≤ 1 and abs(Re) ≤ √5, but the corollary gives only 5/4 and 3, and its Remark 4.6 says that closing this gap remains open.

**Formal proof.** `solution.lean`, accepted by the checker as `own_arXiv_2510_02008_Conjecture_1_1_1_5_aec9a41a` (axioms propext, Classical.choice, Quot.sound). It proves every row of the table. The statement of the containment in the full ellipse below is only in this text; Lean has the two coordinate bounds.

## 1. Containment: every root satisfies x²/5 + y² ≤ 1

Put m = n+1 and write λ = w + 1/w with r = |w| ≥ 1 (possible since w and 1/w give the same λ). By induction

f_n(λ)(w − 1/w) = (−1)^n (w^m − w^{−m}).   (A)

Let t = r − 1/r ≥ 0, B = r + 1/r, and G_0 = 0, G_1 = 1, G_{k+2} = tG_{k+1} + G_k. Then G_k B = r^k − (−1)^k r^{−k}. If t > 1, then G_k > F_k for all k ≥ 2 by induction. Let θ = arg w. For a ≠ 0,

|a − 1/a|² = (|a| + 1/|a|)² − 4cos²(arg a).   (B)

**Claim.** If t > 1 and n ≠ 2, then f_n(λ) ≠ F_m. Suppose equality. By (A) and (B),
F_m²(B² − 4cos²θ) = (r^m + r^{−m})² − 4cos²(mθ).

* m even: (r^m + r^{−m})² = (G_m B)² + 4, so the right side is ≥ G_m²B² > F_m²B², a contradiction.
* m odd: the right side is G_m²B² − 4cos²(mθ) with G_m B > F_m B. As n ≠ 2, m ≥ 5, so F_m ≥ m. For odd m, |cos mθ| ≤ m|cos θ| (induction: cos((m+2)θ) = cos mθ cos 2θ − 2 sin mθ sin θ cos θ). So cos²(mθ) ≤ F_m² cos²θ, and the right side exceeds F_m²(B² − 4cos²θ), a contradiction.

So for n ≠ 2 every root has t ≤ 1. Since λ = B cos θ + i t sin θ and B² = t² + 4 ≤ 5, we get x²/5 + y² ≤ cos²θ + sin²θ = 1. For n = 2 the equation is λ² = 3, with roots ±√3, also inside. This proves (3) and the √5 bound, and refutes (2). ∎

(The inequality |f_n| > F_{n+1} outside the ellipse really fails for n = 2 just outside the ellipse near λ = ±i, so this case has to be separate.)

## 2. Real roots

**On [−2,2]:** |f_n(x)| ≤ n+1. With x = 2cos θ, f_{n+2}(x) − f_n(x) = (−1)^n 2cos((n+2)θ), so |f_{n+2}| ≤ |f_n| + 2.

**On [2,∞):** put q_n(x) = f_n(−x) = (−1)^n f_n(x), so q_{n+2} = x q_{n+1} − q_n, q_0 = 1, q_1 = x. For x ≥ 2, 1 ≤ q_n ≤ q_{n+1}. For 2 ≤ x < y the differences d_n = q_n(y) − q_n(x) satisfy d_0 = 0, d_1 > 0 and d_{n+2} − d_{n+1} = (y−2)d_{n+1} + (d_{n+1} − d_n) + (y−x)q_{n+1}(x) ≥ 0, so q_n is strictly increasing for n ≥ 1. Also q_n(2) ≤ n+1, and q_n(3) ≥ F_{n+1} by induction.

**n ≥ 5.** Here F_{n+1} > n+1, so there is no root in [−2,2], and there is exactly one a > 2 with q_n(a) = F_{n+1}. If n is even, f_n is even and the real roots are exactly ±a. If n is odd, f_n = −q_n < 0 on [2,∞), and the only real root is −a.

**n ≤ 4.** n = 1: λ = −1. n = 2: λ = ±√3. n = 3: λ³ − 2λ + 3 = 0. It has a root −a with 1 ≤ a ≤ 2; here a(a²−2) = 3, and a second real root would force 4a² ≤ 11, hence a² − 2 ≤ 3/4, a ≤ 7/4, a(a²−2) ≤ 21/16 < 3, a contradiction (the quotient x² − ax + a² − 2 has discriminant 8 − 3a² ≥ 0 only if a² ≤ 8/3, which implies 4a² ≤ 11). n = 4: (λ²−4)(λ²+1) = 0, real roots ±2. This proves (4) and (5). ∎

## 3. The n roots are distinct

If f_n(λ) = 0, then w^{2m} = 1 in (A), so |w| = 1 and λ ∈ [−2,2]. By Gauss–Lucas all zeros of f_n′ lie in [−2,2], where |f_n| ≤ n+1 < F_{n+1} for n ≥ 5. So f_n − F_{n+1} has no multiple root. For n ≤ 4 this is checked directly. ∎

## 4. Part (1) fails for n = 8

This refutation is not new (see the table); the proof here was written and formalized separately. The equation is
f_8(λ) − 34 = (λ²+1)·P(λ²), P(z) = z³ − 8z² + 23z − 33.
P has a real root s ∈ (4,5), and P(z) = (z−s)(z² − (8−s)z + (s²−8s+23)), where the quadratic has negative discriminant. So R_8 contains ±√s, ±i and (±x, y) with xy ≠ 0, x² − y² = (8−s)/2 and (x²+y²)² = s²−8s+23. An ellipse Ax²+Bxy+Cy²+Dx+Ey+F = 0 (4AC > B²) through these points has D = E = 0, F = −As, C = As, B = 0, and A ≠ 0. So x² + s y² = s. Eliminating x and y gives
h(s) = −3s⁴ − 2s³ + 153s² − 360s − 28 = 0.
But
(155403s³ + 790164s² − 4449635s − 871109)P + (51801s² − 185554s + 366661)h = 18480089 ≠ 0,
a contradiction. ∎

## Checks

`check.py` (60-digit arithmetic) confirms for 1 ≤ n ≤ 44 the ellipse containment, the real-root counts, the sign for odd n and distinctness; it finds no conic through the roots for 7 ≤ n ≤ 16; and it tests the claim of Section 1 at 300 random points for each n ≤ 30.

## What remains uncertain

* Novelty of (3), (4), (5), the √5 bound and distinctness. The three papers were read, the web was searched, and local copies of several public trackers were searched. Not reachable: Zenodo, the Palomar registry, Semantic Scholar. Part of the GitHub search failed on a rate limit, including the repository search for the paper number. One GitHub issue that names 2510.02008 (the-omega-institute/trureturing 22988) has a title about an unrelated gcd question; its text could not be opened.
* The statement for n = 0 is not considered (f_0 = 1 = F_1 identically).

## References

1. R. Davis, N. Farnsworth, arXiv:2510.02008.
2. E. Gullerud, R. Johnson, aBa Mbirika, arXiv:2201.08490.
3. M. O. Oyengo, *Cassini ovals, translated polynomials, and the arithmetic of their discriminants and resultants*, arXiv:2611.21142.
4. Repository kolinhuang0427/open-math-results, `targets/gullerud-2201.08490-conj5.4`.
