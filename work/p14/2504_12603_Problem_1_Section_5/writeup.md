# A Mazurkiewicz set containing no Hamel function in any direction

**Source.** Cheng-Han Pan, *Mazurkiewicz sets and containment of Sierpiński-Zygmund functions under rotations*, arXiv:2504.12603v2 (Fund. Math. 271, 2025), Section 5, Problem 1: "Is there a Mazurkiewicz set containing no graph of a Hamel function in every direction?"

**Verdict.** Yes, in ZFC.

**Definitions.** A Mazurkiewicz set meets every straight line of R² in exactly two points. A Hamel function (in the sense of Plotka) is h: R → R whose graph is a basis of R² over Q.

**Theorem.** There is a Mazurkiewicz set M such that for every angle θ and every Hamel function h, the graph of h is not contained in the rotation of M about the origin by θ.

This is the strong reading (no direction at all), matching the way the paper's introduction phrases the Sierpiński-Zygmund analogue. It implies the weak reading (not in all directions).

## The configuration

Let C = {(1,0), (1,1), (2,0), (2,1), (3,3), (3,4)} ⊂ Z². No three points of C are collinear (20 triples; checked by `decide` in Lean). For linearly independent vectors a, u of R² and c = (n,q) put P(c) = n a + q u. The six points P(c) lie two each on the three distinct lines na + Ru (n = 1, 2, 3), no three are collinear, and all lie in the 2-dimensional Q-space Qa + Qu.

**Lemma 1.** Let M be a Mazurkiewicz set, d ≠ 0 a direction, u = λd with λ ≠ 0, a not parallel to d, and P(c) ∈ M for all c ∈ C. If G ⊆ M meets every line parallel to d, then G is linearly dependent over Q.

*Proof.* Each line na + Rd (n = 1, 2, 3) meets M exactly in its two configuration points, so G contains one of them. This gives three distinct elements of G in a Q-space of dimension 2. ∎

If the rotation of M by θ contains the graph of h, then the inverse rotation of the graph is such a G for d = the inverse rotation of (0,1). Rotations are Q-linear and injective, so the graph of h is dependent and h is not a Hamel function. It remains to build M containing such a configuration for every d ≠ 0.

## Extension steps

Write D(p,q,r) = det(q-p, r-p). Call A ⊂ R² *good* if 0 ∉ A and no three distinct points of A are collinear. Let c denote the continuum. We use: a union of fewer than c countable sets of reals is not R, because it has cardinality at most κ·ℵ₀ < c with κ < c.

**Lemma 2 (lines).** Let A be good, |A| < c, and ℓ a line. There is a finite F with A ∪ F good and |(A ∪ F) ∩ ℓ| ≥ 2.

*Proof.* While ℓ has at most one point of A, add one point z = p + td of ℓ. It must avoid 0, the points of A, and each line through two distinct points s, s' of A. That line is not ℓ, so it excludes at most one t. Fewer than c values of t are excluded. Do this at most twice. ∎

**Lemma 3 (directions).** Let A be good, |A| < c, d ≠ 0. There are λ ≠ 0 and a not parallel to d such that, with u = λd, the set A ∪ P(C) is good.

*Proof.* First choose λ ≠ 0 such that no s ∈ A is a rational multiple of u = λd. Since 0 ∉ A, each pair (s, rational) excludes at most one λ. Next look for a of the form (t, t²). The following must hold:

1. det(a,u) = t u₂ - t² u₁ ≠ 0. As u ≠ 0, this excludes finitely many t. It makes the points of P(C) nonzero (n ≠ 0 on C), distinct, and no three collinear, since D(P(c),P(c'),P(c'')) = det(a,u) · D(c,c',c'').
2. No P(c) lies on a line through distinct s, s' ∈ A. D(s,s',P(c)) is a polynomial in t of degree ≤ 2 whose coefficients at t² and t are n(s'₁-s₁) and -n(s'₂-s₂), not both zero.
3. No s ∈ A lies on the line through P(c), P(c') with c = (n,q) ≠ c' = (n',q'). Put Δn = n'-n, Δq = q'-q, k = Δn·q - Δq·n. The t³ terms cancel in D(P(c),P(c'),s), and its coefficients at t² and t are -(Δn s₁ - k u₁) and Δn s₂ - k u₂. If both vanish then Δn s = k u. If Δn ≠ 0, s is a rational multiple of u, contrary to the choice of λ. If Δn = 0, then Δq ≠ 0, so k = -Δq·n ≠ 0 and u = 0, a contradiction.

Each condition excludes finitely many t, and there are fewer than c conditions. (1)-(3) give all cases of goodness of A ∪ P(C). ∎

## Recursion

Enumerate all pairs t = (p,d) ∈ R² × R² in order type c. At stage t the set U_t built so far is a union of fewer than c finite sets, so |U_t| < c. It is good, because goodness only concerns triples of points and any three points lie in one earlier good stage. If d ≠ 0, apply Lemma 2 to p + Rd and then Lemma 3 to d. Let M be the union. M is good, so every line has at most two points of M, and by the Lemma 2 steps at least two: M is a Mazurkiewicz set. For every d ≠ 0 it contains a configuration as in Lemma 1. ∎

## Verification

`solution.lean` (same folder) formalizes the statement and the complete proof, without `sorry` or added axioms. It uses Mathlib's affine subspaces with one-dimensional direction for lines, `ncard = 2`, `LinearIndependent ℚ` together with `span ℚ = ⊤` for the graph, and the explicit rotation matrix.

## Remarks and uncertainty

- The configuration has three lines and six points in a 2-dimensional Q-space; four lines and a 3-dimensional space are not needed.
- Only linear dependence of the graph is used, so M in fact contains no Q-linearly independent function graph in any direction.
- Problems 2 and 3 of the paper are not addressed.
- Prior art: web searches found only the paper itself. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and the GitHub issue search was rate limited, so novelty is not certain.

## Correction (December 25, 2026): follows from known results

One line from Theorem 2.2 of M. Bienias, S. Głąb, R. Rałowski, S. Żeberski, 'Two point sets with additional properties', Czechoslovak Math. J. 63 (2013), 1019-1037, https://doi.org/10.1007/s10587-013-0069-2 (a two-point set that is a Hamel basis)

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- C.-H. Pan, arXiv:2504.12603; Fund. Math. 271 (2025).
- K. Plotka, *On functions whose graph is a Hamel basis*, Proc. Amer. Math. Soc. 131 (2003), 1031-1041 (cited through Pan's paper, not read).
