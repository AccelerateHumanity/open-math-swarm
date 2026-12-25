# Positive entropy does not force turbulence, reverse turbulence or semi-turbulence

**Source.** J. Kennedy, C. Mouron, V. Nall, *Turbulent closed relations*, arXiv:2507.02102v1, last Question of Section 7:

> If F ⊂ X × X is a closed relation on a compact metric space X and ent(F) > 0, is (X_F^+, σ_F^+) either turbulent, reverse turbulent, or semi-turbulent?

**Answer: no.** Theorem 1 answers the question as printed with a relation of four points; it is checked in Lean (`solution.lean`).
Theorem 2 shows that the answer stays no if σ may be replaced by any iterate; it is proved below on paper only and rests on a classical existence theorem.

## Definitions and conventions

X_F^+ is the set of sequences (x_0, x_1, …) with (x_i, x_{i+1}) ∈ F, σ is the shift, and ent(F) is the topological entropy of σ (open covers). For a continuous f : Z → Z on a compact metric space:

- *turbulent* (Def. 2.10): there are nonempty closed K, L with |K ∩ L| ≤ 1 and K ∪ L ⊂ f(K) ∩ f(L);
- *semi-turbulent* (Def. 7.1): there are a continuum Y, disjoint closed A, B ⊂ Z and continuous φ : Z → Y, g : Y → Y with gφ = φf, φ(A) ∩ φ(B) = ∅ and φ(A) ∪ φ(B) ⊂ φ(f(A)) ∩ φ(f(B)).

Two points need interpretation.

1. *Reverse turbulent* is used for maps in the paper but never defined. We read it as f(K) ∪ f(L) ⊂ K ∩ L with K, L as in Def. 2.10, by analogy with Defs. 2.15 and 2.16. Another possible reading is that the shift of F^{-1} is turbulent. Both examples below refute that reading too.
2. A and B are taken nonempty in Def. 7.1. Otherwise A = B = ∅ makes every system semi-turbulent.

Under Def. 2.10 as printed, K = L = {p} with f(p) = p is allowed, so every map with a fixed point is turbulent. The examples below have no fixed points.

## Theorem 1 (the question as printed)

Let X = {0, 1, 2} and F = {(0,1), (0,2), (1,0), (2,0)}. Then ent(F) ≥ (log 2)/2 > 0, and (X_F^+, σ) is neither turbulent, nor reverse turbulent, nor semi-turbulent.

A sequence is in X_F^+ exactly when it is 0 at every second place (starting at place 0 or 1) and is an arbitrary element of {1, 2} at the other places. In particular σ has no fixed point.

**Entropy.** Take the cover by the three cylinders {x_0 = a}. The 2^M points 0 w_0 0 w_1 … 0 w_{M-1} … lie in different members of the join of length 2M + 1, so N ≥ 2^M and the entropy is at least (log 2)/2. (Equality holds, but is not needed.)

**Not turbulent.** Suppose K, L are as in Def. 2.10.

(U) If u ∈ K ∪ L and u_0 ≠ 0, then u = σ(p) for some p ∈ K ∩ L. Indeed u has preimages in K and in L; both must start with 0, so they are the same point.

Some u ∈ K ∪ L has u_0 ≠ 0: if z ∈ K starts with 0, its preimage in K does not. Let p ∈ K ∩ L with σ(p) = u; then p_0 = 0. Take preimages k ∈ K and l ∈ L of p; both start with a nonzero letter. By (U), k = σ(p_1) and l = σ(p_2) with p_1, p_2 ∈ K ∩ L. Since |K ∩ L| ≤ 1, p_1 = p_2, so k = l ∈ K ∩ L and hence k = p. But k_0 ≠ 0 = p_0, a contradiction.

**Not reverse turbulent.** If k ∈ K then σ(k) ∈ K ∩ L ⊂ K, hence σ²(k) ∈ K ∩ L. So σ(k) = σ²(k) is a fixed point, and there is none.

**Not semi-turbulent.** Suppose A, B, φ, g, Y are as in Def. 7.1, and put S_1 = φ(A), S_0 = φ(B). These are disjoint nonempty compact sets with S_0 ∪ S_1 ⊂ g(S_0) ∩ g(S_1), because φf = gφ.

- By induction on n, for every word w ∈ {0,1}^n there is y ∈ S_{w_0} with g^i(y) ∈ S_{w_i} for all i < n. Writing y = φ(z_w), we get σ^i(z_w) ∈ φ^{-1}(S_{w_i}) for i < n.
- φ^{-1}(S_0) and φ^{-1}(S_1) are disjoint compact subsets of X_F^+, so there is m such that a point of one and a point of the other always differ within their first m coordinates.
- Hence for w ≠ w' of length n, the points z_w and z_{w'} differ within their first n + m coordinates.
- Points of X_F^+ have at most 2 · 2^M different initial words of length 2M. With n = m + 4 and 2M = 2m + 4 this gives 2^{m+4} ≤ 2^{m+3}, a contradiction. ∎

The last step shows in general that a semi-turbulent system has entropy at least log 2.

**Inverse relation.** F = F^{-1}, so the statements above also hold for the shift of F^{-1}.

**Limits of this example.** σ² *is* separated turbulent: take K, L to be the cylinders [0 1] and [0 2]. This agrees with Theorem 4.2 of the paper, by which every finite F with positive entropy is CR-turbulent. The next theorem removes this limitation.

## Theorem 2 (no iterate helps)

Let M be an infinite compact metric space, f : M → M a minimal homeomorphism with positive entropy, and F ⊂ M × M the graph of f. Then ent(F) > 0, and for every n ≥ 1 the system (X_F^+, σ^n) is neither turbulent, nor reverse turbulent, nor semi-turbulent. The same holds for F^{-1}. By Theorem 3.4 of the paper, F is not CR-turbulent either.

Such f exist by classical results: Hahn and Katznelson (1967), and Grillenberger (1973), who gives strictly ergodic subshifts of any prescribed entropy.

**Proof.** The projection x ↦ x_0 conjugates (X_F^+, σ) to (M, f), and F^{-1} gives (M, f^{-1}), which is also minimal. So it is enough to treat (M, T) with T = f^n.

*Step 1.* M is a finite disjoint union of closed sets P_1, …, P_r with T(P_i) = P_i, each minimal for T.
Let P be a T-minimal set. If E ⊂ f^i(P) is nonempty, closed and T-invariant, then P ∩ f^{-i}(E) is nonempty, closed and T-invariant, so it equals P and E = f^i(P). Thus each f^i(P) is T-minimal. The union of f^i(P) for 0 ≤ i < n is closed and f-invariant, since f^n(P) = P, so it is M. Distinct minimal sets are disjoint.

*Step 2.* Let S be a compact metric space, G : S → S continuous, and S a finite disjoint union of G-minimal closed sets P_i. If K ⊂ S is closed and K ⊂ G(K), then K is a union of some of the P_i, so G(K) = K.
Let z ∈ K ∩ P_i. Choose z_0 = z and z_{j+1} ∈ K with G(z_{j+1}) = z_j. Since G maps each P_l to itself and these sets are disjoint, all z_j lie in P_i. The sets C_m = {y ∈ K ∩ P_i : G^k(y) ∈ K for k ≤ m} are compact and decreasing, and z_m ∈ C_m. A point y in all C_m has its whole forward orbit in K. That orbit is dense in P_i, so P_i ⊂ K.

*Turbulent.* K ∪ L ⊂ T(K) ∩ T(L) gives T(K) = K and T(L) = L by Step 2, so K ∪ L ⊂ K ∩ L. Then K = L is a single point p with T(p) = p, so p is periodic for f. By minimality M is finite, a contradiction.

*Reverse turbulent.* K ∩ L contains T(K), so it is nonempty, and T(K ∩ L) ⊂ K ∩ L. So K ∩ L is one point fixed by T, a contradiction as before.

*Semi-turbulent.* Let gφ = φT. Put S = φ(M) and G = g|_S. Each φ(P_i) is G-minimal, by the argument of Step 1: if E ⊂ φ(P_i) is nonempty, closed and G-invariant, then P_i ∩ φ^{-1}(E) = P_i. Two such sets are equal or disjoint, so S is as in Step 2. The sets K = φ(A) and L = φ(B) satisfy K ∪ L ⊂ G(K) ∩ G(L), so K ∪ L ⊂ K ∩ L by Step 2. This contradicts K ∩ L = ∅ and K ≠ ∅. ∎

## Verification

`solution.lean` proves `¬ Statement` using only the axioms propext, Classical.choice and Quot.sound. It covers Theorem 1 with the paper's open-cover entropy. The limit in the entropy is written as an upper limit; the two agree by subadditivity. Theorem 2 is not formalised.

## What remains uncertain

- The meaning of "reverse turbulent" for maps, discussed above. The answer is no under both readings.
- Whether the question had been answered elsewhere. We found no answer in web searches (paper title, authors, content) or in the public trackers available to us. Some GitHub queries were cut off by rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be opened.
- The two classical references in Theorem 2 were not read in full; we checked their bibliographic data and main claims only in search extracts. Theorem 1 does not depend on them.

## References

1. J. Kennedy, C. Mouron, V. Nall, *Turbulent closed relations*, arXiv:2507.02102 (2025).
2. L. Block, W. Coppel, *Dynamics in one dimension*, Lecture Notes in Math. 1513, Springer, 1992 (as cited in [1]).
3. F. Hahn, Y. Katznelson, *On the entropy of uniquely ergodic transformations*, Trans. Amer. Math. Soc. 126 (1967), 335-360.
4. C. Grillenberger, *Constructions of strictly ergodic systems I. Given entropy*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 25 (1973), 323-334.
